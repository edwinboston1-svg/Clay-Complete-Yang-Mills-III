from pathlib import Path
import json
a=next((Path.home()/'.codex'/'sessions'/'2026'/'12'/'27').glob('*01a2b6e5*.jsonl'))
out=Path(__file__).parent
for n,s in enumerate(a.open(encoding='utf8'),1):
 r=json.loads(s);v=r['payload'];t=v.get('type',''); role=v.get('role')
 if role in ['user','assistant'] and t=='message': m=' '.join(c.get('text','') for c in v.get('content',[]))
 else: m=''
 if n==119:print(v['output'][1]['text'][:3900])
 if 128<n<290 and (t=='function_call_output' or t=='function_call'):
  if t=='function_call' and ('shareAx' in s or 'share' in str(v['arguments'])[:100]):print(n,v.get('name'),v.get('arguments','')[:240])
  elif t=='function_call_output' and any(x in s for x in ['2915','disjoint','History','twins','resident','order of observ']):print(n,t,len(s),str(v.get('output',''))[:150])