import json,re,sys
exec(open('analyse.py').read().split("core={n")[0])
core={n for n,t in thy.items() if t['core']}
txt=open(sys.argv[1]).read()
ends=re.search(r'```ENDS\n(.*?)```',txt,re.S).group(1)
cov=set(done); rows=[]
for l in ends.strip().splitlines():
    mid,*es=l.split(); es=[e.replace('[no_sig_docs]','') for e in es]
    miss=[e for e in es if e not in thy]
    c=set()
    for e in es:
        if e in thy: c|=closure(e)
    new=sorted(c-cov); cov|=c
    th=sum(thy[x]['thms'] for x in new); ln=sum(thy[x]['lines'] for x in new)
    big=max(new,key=lambda x:thy[x]['thms']) if new else '-'
    rows.append((mid,len(new),th,ln,big,thy[big]['thms'] if new else 0,miss))
    print(mid,len(new),th,ln,'largest:',big,thy[big]['thms'] if new else 0,'MISSING:'+','.join(miss) if miss else '',sep='\t')
left=core-cov
print('uncovered core scripts',len(left),'thms',sum(thy[x]['thms'] for x in left))
print(sorted(left)[:40])
nc=[x for x in cov if not thy[x]['core']]; print('non-core pulled in',len(nc),nc[:10])
print('total new',sum(r[2] for r in rows))
