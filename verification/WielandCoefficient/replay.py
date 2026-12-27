"""Check the complete coefficient specialization on the Book's actual locked dependencies."""
import argparse
import hashlib
import json
import shutil
import importlib.util
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

here=Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--shared-git', type=Path, help='Shared checkout containing the unmerged two-sphere source commit')
args = parser.parse_args()
bundle = here.parent
book = Path.cwd()
shared = (args.shared_git or book/'.lake/packages/lean-formalizations').resolve()
spec=importlib.util.spec_from_file_location('fixture',bundle/'WielandPowerAttachment/replay.py')
fixture=importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixture)
git=fixture.git
base=fixture.BASE
source_repo={'book':book,'book-shared':book/'.lake/packages/lean-formalizations','shared':shared}
for repo,sha in [(book,base),(book/'.lake/packages/mathlib',fixture.MATHLIB_PIN),(source_repo['book-shared'],fixture.SHARED_PIN)]:
    assert git(repo,'rev-parse','HEAD').decode().strip()==sha
    print('Verified pin',sha,flush=True)
providers=json.loads((here/'public-providers.json').read_text())
cylinder='f6596507f35e8057e3dc3954e67e226d2c91edaf'
evidence='1ecccd10c7a1e0cb238d7e990de4c6376080ccbc'
plan=[*fixture.GROUPS,('book',cylinder,['HigherToposTheory.Chapter1.SingularPointedHomotopyComparison'])]
for provider in providers:
    mod=provider['module']
    sha=provider['commit']
    path=mod.replace('.','/')+'.lean'
    if git(book,'rev-parse',f'{sha}:{path}').decode().strip()!=provider['blob']:
        raise SystemExit(f'Provider blob mismatch for {mod}')
    plan.append(('book',sha,[mod]))
candidate='32171d4aecdd77c0ef8e44a66fe60b150e6cbb4c'
candidate_modules=['HigherToposTheory.Chapter1.SingularHomotopyGroupComparison',
                   'HigherToposTheory.Chapter1.KanRealizationHomotopyGroupComparison',
                   'HigherToposTheory.Chapter7.WielandPowerAttachmentOrder']
plan.append(('book',candidate,candidate_modules))
local_units=['Applied','WielandConstantLoopStalk','WielandEvaluation','WielandConclusion',
             'PointedWitness','LevelZero','GlobalDimension','GlobalWitness','BasepointTorsion','WielandResult']
lean=shutil.which('lean')
if not lean or 'version 4.36.0' not in subprocess.check_output([lean,'--version'],text=True):
    raise SystemExit('Run with the Book Lean 4.36.0 toolchain')
flags=[lean,'-j1','-M5500','-DwarningAsError=true']
with TemporaryDirectory(prefix='wieland-full-check-') as temp:
    src=Path(temp)/'src'
    lib=Path(temp)/'lib'
    package_paths=sorted((book/'.lake/packages').glob('*/.lake/build/lib/lean'))
    paths=[book/'.lake/build/lib/lean',*package_paths]
    mods={tuple(n.split('.')) for _,_,names in plan for n in names}
    for ns in sorted({m[0] for m in mods}):
        root=next(p/ns for p in paths if (p/ns).is_dir())
        fixture.fill_import_directory(root,lib/ns,mods,(ns,))
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,[lib,*paths])))
    def check(name,data):
        stem=Path(*name.split('.'))
        f=(src/stem).with_suffix('.lean')
        obj=(lib/stem).with_suffix('.olean')
        f.parent.mkdir(parents=True,exist_ok=True)
        obj.parent.mkdir(parents=True,exist_ok=True)
        f.write_bytes(data)
        subprocess.run([*flags,'-R',src,'-o',obj,f],env=env,check=True)
        print('PASS',name,hashlib.sha256(data).hexdigest(),flush=True)
    for owner,rev,names in plan:
        for name in names:
            ref=candidate if name=='HigherToposTheory.Chapter1.EuclideanSpherePower' else rev
            check(name,git(source_repo[owner],'show',ref+':'+name.replace('.','/')+'.lean'))
    for u in local_units:
        data=git(book,'show',evidence+':verification/Wieland/proofs/'+u+'.lean')
        check(u,data)
    integration=(here/'Integration.lean').read_bytes()
    if hashlib.sha256(integration).hexdigest()!='73b81a37a2c2bb464b37c4fb0bdd5f3ae273fc8b6b6eb8eba9abb680c9d1a67a':
        raise SystemExit('Integration.lean differs from the verified source')
    check('Integration',integration)
    names=['verifiedCoefficientEvidence','bottomClass_orderOf','obstruction','obstruction_two']
    audit='import Integration\n'+''.join('#print axioms WielandCoefficientIntegration.'+n+'\n' for n in names)
    subprocess.run([*flags,'--stdin'],input=audit,text=True,env=env,check=True)
