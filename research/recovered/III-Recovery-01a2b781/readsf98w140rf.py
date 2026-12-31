from pathlib import Path
import json
a=next((Path.home()/'.codex'/'sessions'/'2026'/'12'/'27').glob('*01a2b6e5*.jsonl'))
out=Path(__file__).parent
for n,s in enumerate(a.open(encoding='utf8'),1):
 r=json.loads(s);v=r['payload'];t=v.get('type',''); role=v.get('role')
 if role in ['user','assistant'] and t=='message': m=' '.join(c.get('text','') for c in v.get('content',[]))
 else: m=''
 if 105<=n<=176 and (t=='function_call_output' or t=='function_call'): 
  if t=='function_call':print(n,t,v.get('name'),str(v.get('arguments',''))[:210])
  else:print(n,t,len(s),str(v.get('output',''))[:215])
 if n==4806:print(m)