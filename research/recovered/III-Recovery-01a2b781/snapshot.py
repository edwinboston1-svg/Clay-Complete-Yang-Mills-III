from pathlib import Path
import subprocess as sp, zipfile,re,hashlib
out=Path(__file__).parent
root=Path.cwd().parents[1]
a=(out/'III-Where-We-Came-Closest.md').read_text(encoding='utf8')
def batch(tag,paths):
 rev=sp.check_output(['git','rev-parse',tag],cwd=root).decode().strip()
 paths=sorted(set(paths))
 entries=sp.check_output(['git','ls-tree','-r',rev,'--']+paths,cwd=root).decode().splitlines()
 ids={r.split('\t',1)[1]:r.split()[2] for r in entries}
 assert set(paths)==set(ids),set(paths)-set(ids)
 raw=sp.check_output(['git','cat-file','--batch'],input=('\n'.join(ids.values())+'\n').encode(),cwd=root)
 ptr=0
 for name,oid in ids.items():
  j=raw.index(b'\n',ptr)
  a,b,c=raw[ptr:j].split()
  assert a.decode()==oid and b==b'blob'
  archive.writestr(rev[:10]+'/'+name,raw[j+1:j+1+int(c)])
  ptr=j+2+int(c)
 assert ptr==len(raw)
 print(tag,len(paths))
with zipfile.ZipFile(out/'III-sources.zip','w',compression=zipfile.ZIP_DEFLATED) as archive:
 batch('beb73b709b',[*re.findall(r'/III/blob/[0-9a-f]+/([^\)#]+)',a),'DOCS/III-DIOSKOUROI-THE-TWINS-FOR-EXPORT-PREREGISTRATION.md'])
 batch('dddda8d65a',['DOCS/'+p for p in ['STATUS_OF_THE_DEPENDENCY_CHAIN_2026-12-26.md','MASTER_LEDGER_OF_THE_PROOF_2026-12-27.md','MASTER_LEDGER_OF_THE_PROOF_2026-12-27_LEAN_STATEMENTS.md','HANDOFF_2026-12-27_COLD_INTERVAL_AND_SECOND_RUNG_OF_SU2.md','EXCHANGE_ACROSS_A_CLEAN_LAYER_THROUGH_ALL_LEVELS_2026-12-27.md']]+['EXPORT/ym4d_mass_gap.iii.cert','LEAN/aperanton/Aperanton.lean']+['LEAN/aperanton/Aperanton/'+p+'.lean' for p in ['SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D','MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D','ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D','SeparatingConditionalWilsonInformationFromRetainedFieldCovariance4D','ClayCompleteJaffeWittenTarget4D','SignedWilsonIntervals4D','EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D','SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D','MultiChannelGlaserBoostAndOPE4D','TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D','CarriesOfTheThreeTowerPairsOfSU2FromStepsAtInfinitelyManyLevels4D','NestedBallConditionalTowerLaw4D','MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D']])
 for p in Path('OrderedWilsonTraces6B30DE67').iterdir():
  if p.suffix in {'.md','.lean','.cjs','.txt'}:
   z=p.read_bytes()
   assert z==p.read_bytes()
   archive.writestr('separate-continuation-snapshot/'+p.as_posix(),z)
with zipfile.ZipFile(out/'III-sources.zip') as archive:print(len(archive.namelist()),archive.testzip())