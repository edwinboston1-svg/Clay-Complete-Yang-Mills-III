from pathlib import Path
import json
for f in (Path.home()/'.codex'/'sessions').glob('2026/12/*/*.jsonl'):
 if f.stat().st_size<500000 or '01a2b781-f718' in f.name:continue
 with f.open(encoding='utf8') as a:
  us=[]; ref=[]
  for line in a:
   if '"role":"user"' in line[:360] or '"role":"assistant"' in line[:360] and any(x in line for x in ['6b30d11d','faa749640a50','Reviewing III','2915 and 2916','2915/2916']):
    r=json.loads(line); v=r['payload'];m=' '.join(c.get('text','') for c in v.get('content',[]))
    if 'AGENTS.md instructions' in m[:160] or m.startswith('<'):continue
    if v.get('role')=='user': us.append((r['timestamp'],m[:120]))
    if any(x in m for x in ['6b30d11d','faa749640a50','Reviewing III','2915 and 2916','2915/2916']):ref.append((r['timestamp'],m[:140]))
 if ref or len(us)>3 or f.stat().st_size>30000000:print(f.name,len(us),us[:1],us[-1:],len(ref),ref[:2])
