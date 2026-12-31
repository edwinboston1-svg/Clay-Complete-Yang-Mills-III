from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import re
root=Path(__file__).resolve().parent
src=root/'originals'
lean=root/'modules'
lean.mkdir(exist_ok=True)
reports=[]
for file in sorted(src.glob("*.zip")):
    with ZipFile(file) as z:
        assert z.testzip() is None
        names=z.namelist()
        assert len(names)==len(set(names))
        report=[file.name, '  CRC OK']
        for manifest in (f for f in names if f.startswith('SHA256SUMS')):
            n=0
            for row in z.read(manifest).decode('utf8').splitlines():
                if not row.strip(): continue
                digest,path=row.split(maxsplit=1)
                path=path.lstrip('*').removeprefix('./')
                if path not in names:
                    report.append(f"  Manifest external {path}")
                    continue
                assert sha256(z.read(path)).hexdigest()==digest,(file,path)
                n+=1
            report.append(f'  Matching included SHA256 entries {n}')
        for m in names:
            if m.endswith('.lean'):
                data=z.read(m)
                target=lean/Path(m).name
                if target.exists(): assert target.read_bytes()==data
                else: target.write_bytes(data)
                count=len(re.findall(rb"(?m)^(?:private )?(?:theorem|lemma) ",data))
                report.append(f"  {m}   lemma/theorem lines {count}")
            if m.endswith('.md') and 'README' not in m:
                data=z.read(m)
                matches=[f.name for f in src.glob("*.md") if f.read_bytes()==data]
                report.append(f"  {m} matches {matches}")
                if m.endswith('/WilsonVolume.md'): (root/'reference'/'WilsonVolume.md').write_bytes(data)
            if m.endswith(('Lean.txt','LeanChecks.txt','MutationChecks.txt')):
                log=z.read(m).decode('utf8',errors='replace')
                report.append(f"  {m}   control rejected {log.count('control rejected')}   axiom lines {log.count('depends on axioms')}")
        reports+=report
print('\n'.join(reports))
(root/'verification.txt').write_text('\n'.join(reports)+'\n',encoding='utf8')
