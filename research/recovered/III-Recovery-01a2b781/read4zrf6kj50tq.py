from pathlib import Path
import sqlite3,json
p=next((Path.home()/'.codex'/'skydive'/'tasks').rglob('primary.sqlite3'))
db=sqlite3.connect(p.as_uri()+'?mode=ro',uri=True,timeout=1)
db.execute('pragma query_only=on')
id='6b30d11d-fb70-83e9-b10a-796dbc434038'
out=Path(__file__).parent
for t, in db.execute("select name from sqlite_master where type='table'"):
 print(t,",".join(r[1] for r in db.execute('pragma table_info("'+t+'")'))[:230])