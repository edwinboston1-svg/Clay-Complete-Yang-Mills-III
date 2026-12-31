"""Reproduce SYSTATIKON and, with --repo, read PARAMONE's archive.
Python 3.10+. Read only. No network. No resident execution.
"""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
from struct import iter_unpack
import argparse
import hashlib
import csv

def decision(sets):
    common=set.intersection(*sets)
    if len(common)==1:
        return 'CHOSEN'
    return 'LOT' if common else 'ESCALATED'

def grid():
    counts=Counter()
    pairwise=incremental=0
    # Negate cost so larger always means better. Each row gives every
    # three-action agenda the same weight, as in the synthetic experiment.
    types=list(product([0,-1],[0,1],[0,1],[0,2,1]))
    for agenda in product(types,repeat=3):
        sets=[{i for i,v in enumerate(column) if v==max(column)}
              for column in zip(*agenda)]
        old,new=decision(sets[:3]),decision(sets)
        counts[old,new]+=1
        if new=='ESCALATED' and all(a&b for a,b in combinations(sets,2)):
            pairwise+=1
            incremental+=old!='ESCALATED'
    labels=['CHOSEN','LOT','ESCALATED']
    mat=[[counts[x,y] for y in labels] for x in labels]
    assert mat==[[3318,0,3081],[1032,438,285],[0,0,5670]]
    assert (pairwise,incremental)==(234,162)
    print('Nonempty agendas',sum(counts.values()),'transitions',labels,mat)
    print('Pairwise agreement with empty global intersection',pairwise,
          'of which newly escalated',incremental)
    # A 13,825th input, the empty agenda, is REFUSED in both arms.

def books(repo):
    rows=0
    picks=Counter()
    types=Counter()
    purchases=[]
    minimum_residue=None
    table=Path(__file__).with_name('volumes.csv')
    with table.open(newline='') as f:
        for row in csv.DictReader(f):
            path=Path(repo)/'STDLIB/build/paramone'/row['filename']
            data=path.read_bytes()
            # Git blob object ID. Check the precise snapshot before counting.
            header=('blob '+str(len(data))+'\0').encode()
            if hashlib.sha1(header+data).hexdigest()!=row['blob']:
                raise ValueError(f'Snapshot differs from the report for {path.name}')
            assert len(data)==32*int(row['records'])
            got=Counter((k,v) for a,b,k,v in iter_unpack('<QQQQ',data)
                        if (a,b)==(7,6))
            assert got==Counter({(3,64):int(row['escalated_no_pick'])})
            for i,(a,b,k,v) in enumerate(iter_unpack('<QQQQ',data),1):
                types[a,b]+=1
                if (a,b)==(9,8):
                    purchases.append((path.name,i,k,v))
                if (a,b)==(5,2):
                    minimum_residue=v if minimum_residue is None else min(minimum_residue,v)
            rows+=len(data)//32
            picks.update(got)
    assert rows==155644 and picks==Counter({(3,64):16067})
    assert types[5,2]==16085 and minimum_residue==1
    assert types[9,9]==0 and purchases==[('day.book',4019,2,644),
        ('day.book',4024,9,58247),('day.book',4030,9,23)]
    print('SENSE count',types[5,2],'minimum residue',minimum_residue)
    print('BUY records (volume, row, port, pairs)',purchases,'MINT records',types[9,9])
    print('PARAMONE records',rows,'PICK (outcome, index)',picks)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser=argparse.ArgumentParser()
    parser.add_argument('--repo',help='local III root for the archived books')
    args=parser.parse_args()
    grid()
    if args.repo:
        books(args.repo)
    else:
        print('Archive not checked. Supply --repo for the 38 day books.')
