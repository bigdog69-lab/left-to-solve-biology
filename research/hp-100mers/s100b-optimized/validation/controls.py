from pathlib import Path
import runpy
import numpy as np
here=Path(__file__).resolve().parent
base=here.parents[1]/'s100b-python'/'validation'
source=here.parent/'candidate'/'run.py'
if not __debug__: raise RuntimeError("Keep assertions enabled")
m=runpy.run_path(str(source))
m['check_walk']()
for name in ('score_controls','join_controls','check_families'):
    t=runpy.run_path(str(here/(name+'.py')))
    if name=='score_controls':
        t['main'](m['score'])
    elif name=='join_controls':
        t['check_tables'](m)
        t['check_pairs'](m['raw_pairs'])
        t['check_window'](m['board_data'],m['assemble'])
    else:
        control=t['run']
# Inspect closures of the two factories by returning their local dictionaries.
s=source.read_text()
for name in ('place','late'):
    old='    return '+name+'\n\n'+name+' = _make_'
    assert s.count(old)==1
    s=s.replace(old,'    return locals()\n\n'+name+' = _make_')
mods=dict(__name__='controls')
exec(compile(s,'factory-controls','exec'),mods)
b=runpy.run_path(str(base/'check_front.py'))['layouts'](40000)
assert np.array_equal(m['preliminary'](b),np.arange(b.shape[1]))
assert np.array_equal(m['late'](b),np.arange(b.shape[1]))
print('Preliminary and late layouts',b.shape[1])
for file,values in [('check_placement.py',dict(_module=mods['place'])),('check_late.py',dict(module=mods['late'])),('check_square.py',{})]:
    print(file,flush=True)
    runpy.run_path(str(base/file),init_globals=values,run_name='__main__')
print('Varying projection heights')
runpy.run_path(str(here/'height_control.py'),init_globals=dict(module=mods['late']),run_name='__main__')
ham=runpy.run_path(str(here/'hamiltonian.py'))['hamiltonian_layouts'](m['S100B'])
assert len(ham.T)>3000
for f in ('preliminary','late'):
    assert np.array_equal(m[f](ham),np.arange(ham.shape[1]))
print('Hamiltonian layouts',ham.shape[1])
print('A E pairs cut+edge quotas symmetry_ties assembled')
control([m])
