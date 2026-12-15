def bands(lean,R,initial):
    """Cross-check the discrete Checks of Svyable/500 at the source parameters."""
    text=(lean/'Fifth.lean').read_text()
    assert initial==F(1,5) and R>=10000
    assert 'theorem deficit_fifth (hr : 10000 ≤ r)' in text
    assert 'deficit_fifth' in (lean.parent/'Bound.lean').read_text()
    assert '(1:ℝ)/5 < d i + d j' in (lean/'RankCredit.lean').read_text()
    right=list(map(int,re.findall(r'by_cases h : 10000\*m ≤ (\d+)\*r',text)))+[2000]
    rows=[dict((k,int(v)) for k,v in re.findall(r'\((\w):=(\d+)\)',ln)) for ln in text.splitlines() if 'exact band (' in ln]
    assert len(rows)==16
    pos=1111
    for row,end in zip(rows,right,strict=True):
        l,u,w,a,b,c,q,z=[row[k] for k in 'luwabcqz']
        assert pos==l<u==end<=2000 and 0<b<=a<=10000 and 0<q<=10000
        n=2000-l
        assert u*n+10000 < w*w
        for d,y in [(u,a),(n,b)]:
            assert (2*(w+1)+y)*(y+1)<19998*(y-d)
        assert c+3*(w+1)+2*a+2==10000 and q+1==w+a
        assert a<=c and 2*b<=c and 2*a<=c+l
        t=2*(w+1)+b
        assert t<19998 and (z==0 or (19998-t)*z+10**6*t<=1999800*l)
        assert q*(c+n)>10000*n
        assert 20000*q*(c+u)+200*c*z>200000000*u+z*z
        pos=u
    assert pos==2000
    print('Pair reserve',initial,'using',len(rows),'closed intervals.')
