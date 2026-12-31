from pathlib import Path
import sqlite3,json
p=next((Path.home()/'.codex'/'skydive'/'tasks').rglob('primary.sqlite3'))
db=sqlite3.connect(p.as_uri()+'?mode=ro',uri=True,timeout=1)
db.execute('pragma query_only=on')
id='6b30d11d-fb70-83e9-b10a-796dbc434038'
out=Path(__file__).parent
for t in ['tasks','history_items']:
 print(t,db.execute(f"select count(*),typeof(record),sum(instr(record,? )>0),sum(instr(record,'faa749640a50')>0), sum(instr(record,'Reviewing III')>0) from {t}",(id,)).fetchall())
for f in (Path.home()/'.codex'/'sessions').glob('2026/12/*/*.jsonl'):
 if f.stat().st_size<30000000:continue
 print(f.name)
 with f.open(encoding='utf8') as a:
  us=[]
  for line in a:
   if '"user_message"' in line[:160]:
    r=json.loads(line)
    m=r['payload']['message']
    if 'AGENTS.md instructions' not in m[:160]: us.append((r['timestamp'],m[:125]))
 print(len(us),us[:1],us[-1:])
