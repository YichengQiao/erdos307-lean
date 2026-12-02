from halves import gp,here
import json,os
os.chdir(here)
y=json.loads((here/'mass-candidate.json').read_text())['y']
print('PARI ECPP candidate digits',len(str(y)),flush=True)
assert gp('default(nbthreads,2);c=primecert('+str(y)+');writebin("mass-y.ecpp",c);print(primecertisvalid(c))','1700M')==['1']
assert gp('c=read("mass-y.ecpp");print([c[1][1]=='+str(y)+',primecertisvalid(c)])')==['[1, 1]']
print('exact read-back valid',flush=True)
