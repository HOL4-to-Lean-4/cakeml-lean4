import json,os,collections
thy=json.load(open('scripts.json'))
done=set()
for m in ('milestone1','milestone2'):
    for l in open(f"{os.environ.get('MANIFEST','manifest')}/{m}/theories.tsv"):
        p=l.split('\t')[0]
        if p.endswith('Script.sml'):
            for n,t in thy.items():
                if t['path']==p: done.add(n)
EXCL=set()
def closure(r):
    seen,st=set(),[r]
    while st:
        x=st.pop()
        if x in seen or x not in thy: continue
        seen.add(x); st+=thy[x]['anc']
    return seen
def info(r):
    c=closure(r); new=[x for x in c if x not in done]
    return len(c),sum(thy[x]['thms'] for x in c),len(new),sum(thy[x]['thms'] for x in new),sum(thy[x]['lines'] for x in new)
core={n for n,t in thy.items() if t['core']}
print('done scripts',len(done),'thms',sum(thy[x]['thms'] for x in done))
# sinks
used=set(a for n in core for a in thy[n]['anc'])
sinks=sorted(core-used)
by=collections.defaultdict(lambda:[0,0,0])
for n in core:
    d='/'.join(thy[n]['path'].split('/')[:2]) if not thy[n]['path'].startswith('compiler/backend') else '/'.join(thy[n]['path'].split('/')[:3])
    by[d][0]+=1;by[d][1]+=thy[n]['thms'];by[d][2]+=thy[n]['lines']
with open('dirs.tsv','w') as f:
    f.write('dir\tscripts\ttheorems\tlines\n')
    for d,v in sorted(by.items()): f.write(f'{d}\t{v[0]}\t{v[1]}\t{v[2]}\n')
cands=sorted(set([n for n in core if any(k in thy[n]['path'] for k in ('/proofs/','Proof','Sound','Correct','correct'))]+sinks))
with open('targets.tsv','w') as f:
    f.write('theory\tpath\tclosure_scripts\tclosure_thms\tnew_scripts_vs_M1M2\tnew_thms_vs_M1M2\tnew_lines\tsink\n')
    for n in cands:
        a=info(n); f.write(f"{n}\t{thy[n]['path']}\t"+'\t'.join(map(str,a))+f"\t{'yes' if n in sinks else ''}\n")
with open('scripts.tsv','w') as f:
    f.write('theory\tpath\tthms\tdefs\tlines\tdone\tcore_ancestors\n')
    for n in sorted(core,key=lambda n:thy[n]['path']):
        t=thy[n]; f.write(f"{n}\t{t['path']}\t{t['thms']}\t{t['defs']}\t{t['lines']}\t{'M1/M2' if n in done else ''}\t{' '.join(a for a in t['anc'] if a in core)}\n")
for n in ['compilerProof','backendProof','x64_configProof','source_to_flatProof','inferSound','bigSmallEquiv','pegComplete','holConsistency','basisProg','flat_elimProof','clos_to_bvlProof','data_to_wordProof','word_to_stackProof','lab_to_targetProof','x64BootstrapProof']:
    if n in thy: print(n,thy[n]['path'],info(n))
    else: print(n,'?')
print('sinks',len(sinks)); print('whole core new thms', sum(thy[x]['thms'] for x in core-done))
