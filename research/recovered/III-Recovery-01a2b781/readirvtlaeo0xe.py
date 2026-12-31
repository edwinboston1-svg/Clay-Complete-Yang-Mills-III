from pathlib import Path
import json
a=next((Path.home()/'.codex'/'sessions'/'2026'/'12'/'27').glob('*01a2b6e5*.jsonl'))
out=Path(__file__).parent
for n,s in enumerate(a.open(encoding='utf8'),1):
 r=json.loads(s);v=r['payload'];t=v.get('type',''); role=v.get('role')
 if role in ['user','assistant'] and t=='message': m=' '.join(c.get('text','') for c in v.get('content',[]))
 else: m=''
 if m and not m.startswith(('<','# AGENTS.md')) and (role=='user' or v.get('phase')=='final_answer' or n<120):print(n,r['timestamp'][11:19],role,m[:2300 if n<650 and v.get('phase')=='final_answer' else 195])
 if n<155 and t=='function_call_output' and any(q in s for q in ('Reviewing III','6b30de67','6b30d11d','2915')):print(n,t,len(s),str(v.get('output',''))[:96])
