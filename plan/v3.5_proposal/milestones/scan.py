import os,re,json,sys
ROOT=sys.argv[1]; OUT=sys.argv[2]
CORE_EX=('examples/','pancake/','tutorial/','unverified/','developers/')
thy={}
for d,_,fs in os.walk(ROOT):
    if '/.git' in d: continue
    for f in fs:
        if not f.endswith('Script.sml'): continue
        p=os.path.join(d,f); rp=os.path.relpath(p,ROOT)
        s=open(p,errors='ignore').read()
        m=re.search(r'^Theory\s+(\S+)',s,re.M)
        name=(m.group(1) if m else f[:-10]).split('[')[0]
        anc=[]
        m2=re.search(r'^Ancestors\s*\n?(.*?)(?=^\S)',s[m.end() if m else 0:],re.M|re.S)
        if m2: anc=[a.split('[')[0] for a in m2.group(1).split()]
        if not m: anc+=re.findall(r'\b(\w+)Theory\b',s[:4000])
        s2=re.sub(r'\(\*.*?\*\)','',s,flags=re.S)
        st=dict(thms=len(re.findall(r'^(?:Theorem|Triviality)\s',s2,re.M))+len(re.findall(r'\b(?:store_thm|save_thm)\s*\(',s2)),
                defs=len(re.findall(r'^Definition\s',s2,re.M))+len(re.findall(r'\bDefine\s*`',s2)),
                lines=s.count('\n'))
        key=name if name not in thy else name+'@'+rp
        thy[key]=dict(name=name,path=rp,anc=anc,core=not rp.startswith(CORE_EX),**st)
import collections, os.path as op
byname=collections.defaultdict(list)
for k,t in thy.items(): byname[t['name']].append(k)
def pref(a,b): return len(op.commonpath([op.dirname(a),op.dirname(b)])) if a and b else 0
for k,t in thy.items():
    res=set()
    for a in t['anc']:
        c=byname.get(a)
        if not c: continue
        res.add(max(c,key=lambda x:(thy[x]['core']==t['core'],pref(thy[x]['path'],t['path']))))
    t['anc']=sorted(res)
json.dump(thy,open(OUT,'w'),indent=0)
core=[t for t in thy.values() if t['core']]
print(len(thy),'scripts;',len(core),'core;',sum(t['thms'] for t in core),'core thms;',sum(t['lines'] for t in core),'lines')
