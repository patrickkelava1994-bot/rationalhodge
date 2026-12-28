import json
from pathlib import Path
import fermat_cert_atlas as a

m=50
report=json.loads(Path('direct/atlas_50_deep.json').read_text())
row=report['degrees'][0]
assert row['m']==m and row['orbit_count']==17
expected=[1,7,27,30,41,44]
assert row['open_reps']==[expected]
terminal=[4,14,24,30,34,44]
mid=[4,7,24,30,41,44]
terminal_cert=a.find_aoki(m,terminal)
assert terminal_cert and terminal_cert['kind']=='aoki'
step2={'kind':'twopair','x':14,'y':16,'quad':[7,16,36,41],'sext':terminal,'member':mid,'sub':terminal_cert}
step1={'kind':'twopair','x':4,'y':24,'quad':[1,26,27,46],'sext':mid,'member':expected,'sub':step2,'degree':m}

def verify(m,w):
    member=w['member']; k=w['kind']
    assert a.check_is_hodge(m,tuple(member))
    if k in ('cancel1','cancel2','vp','zst'):
        assert a.my_check_cert(m,member,w)
    elif k=='aoki':
        d=w['d']; t=w['unit']; n=w['a']; delta=w['delta']
        from math import gcd
        assert gcd(t,m)==1 and m%d==0 and 0<n<m and (d*n)%m
        assert sorted((t*x)%m for x in member)==sorted(delta)
        assert (delta,n) in a.aoki_family(m,d)
        assert a.check_is_hodge(m,tuple(delta))
    elif k=='twopair':
        x,y=w['x'],w['y']; q,s=w['quad'],w['sext']
        assert 0<x<m and 0<y<m and len(q)==4 and len(s)==6
        assert sorted(member+[x,m-x,y,m-y])==sorted(q+s)
        assert a.check_is_hodge(m,tuple(q)) and a.check_is_hodge(m,tuple(s))
        assert w['sub']['member']==s
        verify(m,w['sub'])
    else: raise ValueError(k)

for o in row['orbits']:
    if o['rep']==expected:
        assert o['status']=='OPEN'
        o.update(status='twopair',witness=step1)
    assert o['witness']
    assert tuple(sorted(o['witness']['member'])) in a.galois_orbit(m,o['rep'])
    verify(m,o['witness'])
from collections import Counter
row['orbit_kinds']=dict(Counter(o['status'] for o in row['orbits']))
row['open_reps']=[]
report['open_frontier']={}
report['scope'] += '; WST augmentation: the missing direct-run orbit is supplied by a nested two-pair certificate; not the original deep-search output; Lean uncompiled'
report['augmentation']={'source':'WST degree-50 stable-chain witness','original_direct_lift_depth':0,'missing_orbit':expected,'verification':'Every representative, Hodge condition, and recursive certificate checked in Python; Lean not qualified.'}
Path('supplement/atlas_50_wst_augmented.json').write_text(json.dumps(report,indent=1)+'\n')
Path('supplement/FermatFourfoldHodgeNext_50_WST_augmented.lean').write_text(a.emit_lean_fragment({m:row}))
print('Validated',len(row['orbits']),'of',row['orbit_count'],'orbits; kinds:',row['orbit_kinds'])
