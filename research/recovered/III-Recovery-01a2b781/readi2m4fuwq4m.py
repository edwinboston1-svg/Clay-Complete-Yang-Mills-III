from pathlib import Path
import json,zipfile,shutil,hashlib
out=Path(__file__).parent
f=next((Path.home()/'.codex'/'sessions'/'2026'/'12'/'27').glob('*01a2b781-f718*.jsonl'))
for n,s in enumerate(f.open(encoding='utf8'),1):
 if 'function_call_output' in s[:230] and 'diamond was III' in s:
  v=json.loads(s)['payload']['output'][1]['text'];assert v.startswith('Reviewing III’s History')
  (out/'Shared-conversation.txt').write_text(v,encoding='utf8',newline='\n')
  print(len(v));break
with zipfile.ZipFile(out/'III-Reproduction-Kit.zip') as z:
 for info in z.infolist():
  assert Path(info.filename).parent.as_posix()=='III-Reproduction-Kit'
  z.extract(info,out)
 for fn in ['resident.log','wilson.log','graphs.log','ordered.log']:
  print(z.read('III-Reproduction-Kit/'+fn).decode()[-490:])
