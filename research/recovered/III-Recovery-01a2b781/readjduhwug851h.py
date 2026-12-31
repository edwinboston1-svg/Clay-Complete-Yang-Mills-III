from pathlib import Path
import json
f=next((Path.home()/'.codex'/'sessions'/'2026'/'12'/'27').glob('*01a2b781-f718*.jsonl'))
for n,s in enumerate(f.open(encoding='utf8'),1):
 if 'function_call_output' in s[:230] and ('Reviewing III’s History\u005cnThis is a copy' in s or 'My pick is the moment' in s or 'diamond was III' in s):
  v=json.loads(s)['payload']['output'];print(n,len(s),str(v)[:120])