import os,re,sys
sys.argv=['x',os.environ.get('CAKEML','/home/user/cakeml')]
exec(open(os.environ.get('CLOSURE_SCAN','closure_scan.py')).read().split("def report")[0])
done=set()
for m in ('milestone1','milestone2'):
    for l in open(f'/home/user/cakeml-lean4/manifest/{m}/theories.tsv'):
        p=l.split('\t')[0]
        if p.endswith('Script.sml'): done.add(os.path.basename(p)[:-len('Script.sml')])
rows=[]
for t,(p,anc,s) in thy.items():
    if not p.startswith('compiler/'): continue
    if 'Proof' not in t and 'proof' not in p: continue
    c=closure(t)-EXCL
    new=[x for x in c if x not in done]
    th=sum(stats(thy[x][2])['thms'] for x in new); ln=sum(stats(thy[x][2])['lines'] for x in new)
    rows.append((th,len(new),ln,t,p))
rows.sort()
for r in rows[:30]: print(*r,sep='\t')
for t in ['source_to_sourceProof','flat_elimProof','source_evalProof']:
    c=closure(t)-EXCL; new=sorted(x for x in c if x not in done)
    print(t,[(x,stats(thy[x][2])['thms'],stats(thy[x][2])['defs']) for x in new])
