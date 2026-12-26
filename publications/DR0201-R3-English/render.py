"""Build the English monograph in its own directory; Python 3, ReportLab, Windows fonts."""
from pathlib import Path
from xml.sax.saxutils import escape
from reportlab.lib import colors
from reportlab.lib.pagesizes import A4
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph, Table, TableStyle
import os,re
os.chdir(Path(__file__).resolve().parent)
for face, f in [('Ser','times'),('Bold','timesbd'),('S','segoeui'),('H','segoeuib'),('Code','consola'),('Math','seguisym')]:
    pdfmetrics.registerFont(TTFont(face, 'C:/Windows/Fonts/'+f+'.ttf'))
pdfmetrics.registerFontFamily('Ser',normal='Ser',bold='Bold')
W,H=A4
L=58
A=W-2*L
ink,blue,teal,rust,gray,pale,ice,rule = map(colors.HexColor,['#192D37','#173850','#00665F','#A13C21','#4E626A','#E2F2EE','#F1F5F7','#C5D6DA'])
def rich(s):
    def jump(m):
        token=m[0]
        if token[0]=='[':
            n=int(m[1])
            target=44 if n<=12 else 45 if n<=16 else 47
        else:
            target=46 if token[0]=='M' else 41+(int(token[1:])-1)//30
        return f'<link href="#{target}" color="#00665F">{token}</link>'
    val=re.sub('([∪⇒⇔∘∧∨⊕⊗⊨])',r'<font name="Math">\1</font>',re.sub(r'\*\*(.+?)\*\*',r'<b>\1</b>',escape(s)))
    if not re.match(r'^(?:\[\d+\] |[LM]\d\d\s+)',s):
        val=re.sub(r'\b[LM]\d\d\b|\[([1-9]|1\d|2[0-4])(?:[,–][^\]]*)?\]',jump,val)
    return val
c=Canvas('Nullivance-Foundations-R3-EN.pdf',pagesize=A4,invariant=1)
c.setTitle('Foundations of Nullivance: From Two Evidence Channels to State-Changing Measurements')
c.setAuthor('Trinh Tung Lam')
def text(x,y,s,sz=10,col=ink,f='S',center=False):
    c.setFillColor(col);c.setFont(f,sz)
    (c.drawCentredString if center else c.drawString)(x,y,s)
def line(x,y,X,Y,col=rule,w=1):
    c.setStrokeColor(col);c.setLineWidth(w);c.line(x,y,X,Y)
def rect(x,y,w,h,col):
    c.setFillColor(col);c.rect(x,y,w,h,stroke=0,fill=1)
def point(x,y,col):
    c.setFillColor(col);c.circle(x,y,4,fill=1,stroke=0)
def par(s,font,size,lead,col):
    return Paragraph(rich(s),ParagraphStyle('p',fontName=font,fontSize=size,leading=lead,textColor=col,spaceAfter=0,splitLongWords=True))
def diagram(name,y,h):
    c.saveState();c.translate(L,y)
    rect(0,0,A,h,ice)
    if name=='window':
        text(16,h-16,'Gap before each reading   /   units of 1/128',10,blue,'H')
        line(21,24,A-21,24)
        for i,v in enumerate([8,12,20,29,21.5,6.75,0]):
            x=46+i*63
            rect(x-12,24,24,3*v,teal if v>16 else gray)
            text(x,10,'n = '+str(i),9,ink,'S',True)
            text(x,28+3*v,str(v),9,blue,'H',True)
        line(18,72,A-20,72,rust,1.2)
        text(A-110,78,'Cutoff 2ε = 16',9,rust,'H')
    elif name=='chain':
        for i,(a,b) in enumerate([('State','α and Θ'),('Evidence','(t, f)'),('Bit pattern','00, 10, 01, 11'),('Conclusion','signed test')]):
            x=11+i*119
            rect(x,30,99,49,teal if i==0 else blue)
            text(x+49,60,a,10,colors.white,'H',True);text(x+49,42,b,9,colors.white,'S',True)
            if i!=3:text(x+109,51,'→',13,teal,'S',True)
        text(11,10,'FIGURE 1    A well-defined forward calculation need not be reversible.',9,gray)
    elif name=='quadrants':
        for i,j,t,shade in [(0,0,'00   N',colors.white),(1,0,'10   T',pale),(0,1,'01   F',colors.HexColor('#FBE9DF')),(1,1,'11   B',colors.HexColor('#E4E6F8'))]:
            x=54+89*i;z=38+59*j
            rect(x,z,89,59,shade);text(x+43,z+24,t,12,blue,'H',True)
        line(143,38,143,156,gray);line(54,97,232,97,gray)
        text(143,23,'Support t increases to the right',9,teal,'H',True)
        c.saveState();c.translate(20,97);c.rotate(90);text(0,0,'Opposition f increases',9,teal,'H',True);c.restoreState()
        text(34,94,'0.5',8);text(146,161,'0.5',8)
        for k,(a,b) in enumerate([('T','Support only'),('F','Opposition only'),('B','Both reach threshold'),('N','Neither reaches threshold')]):
            text(265,137-k*27,a,11,teal,'H');text(288,137-k*27,b,10)
        text(12,6,'FIGURE 2    At 0.5, equality counts as passing. Bit order: support, opposition.',8.8,gray)
    elif name=='tree':
        text(A/2,88,'T⁺(p ∨ q),   T⁻p,   T⁻q'.replace('∨','or'),11,blue,'Ser',True)
        for x,atom in [(119,'p'),(357,'q')]:
            line(A/2,81,x,60,teal,1.4)
            text(x,44,f'T⁺{atom}   and   T⁻{atom}',12,rust,'Ser',True)
            text(x,27,'Closed on '+atom,9,teal,'H',True)
        text(12,6,'FIGURE 3    Each branch contains opposite demands on the same channel.',8.8,gray)
    elif name=='cuts':
        a=lambda t:25+(A-50)*t
        rect(a(.5),46,a(.75)-a(.5),38,pale)
        line(25,60,A-25,60,blue,1.3)
        for t,s in [(0,'0'),(.25,'0.25'),(.5,'0.50'),(.75,'0.75'),(1,'1')]:
            x=a(t);line(x,52,x,68,blue);text(x,35,s,9,blue,'S',True)
        for t,s in [(.55,'x = 0.55'),(.7,'y = 0.70')]:
            point(a(t),60,rust);text(a(t),89,s,9,rust,'H',True)
        line(a(.6),50,a(.6),75,teal,1.3);text(a(.6),24,'0.60',9,teal,'H',True)
        text(12,6,'FIGURE 4    The three original cuts miss the gap. Adding 0.60 separates the points.',8.8,gray)
    elif name=='responses':
        for j, (label, ys) in enumerate([('Flat',[1,1,1]),('Folded',[1,0,1]),('Standard',[0,.5,1])]):
            x=28+j*155
            text(x+55,126,label,10,blue,'H',True)
            line(x,47,x,113,gray);line(x,47,x+110,47,gray)
            line(x+55,47,x+55,113,rule)
            text(x-11,107,'1',8,gray)
            for i,v in enumerate(ys):
                a=x+55*i;b=47+66*v
                if i:line(a-55,47+66*ys[i-1],a,b,teal,2)
                text(a,31,['0','1/2','1'][i],9,gray,'S',True)
            point(x+55,47+66*ys[1],rust)
        text(12,9,'FIGURE 5    Response g versus original structure. Red marks the neutral response.',9,gray)
    elif name=='noise':
        text(16,94,'Gap = 2ε',10,blue,'H')
        text(16,46,'Gap > 2ε',10,blue,'H')
        for y,start in [(96,290),(49,327)]:
            for a,b,col in [(170,290,teal),(start,start+120,rust)]:
                line(a,y,b,y,col,3)
                for x in [a,b]:line(x,y-6,x,y+6,col,1)
                point((a+b)/2,y,col)
        point(290,96,blue)
        text(290,110,'shared reading',9,blue,'H',True)
        text(12,10,'FIGURE 6    Each interval has radius ε. Closed intervals that just touch still intersect.',9,gray)
    else:
        for x,t in [(107,'Row 0'),(249,'Row 1'),(390,'Intersection')]:text(x,105,t,10,blue,'H',True)
        for i,t in enumerate(['A','B']):
            z=69-35*i;text(16,z+3,t,11,teal,'H')
            for x,a in [(107,'[40, 60]'),(249,'[30, 80]' if i==0 else '[35, 80]'),(390,'[40, 60]')]:
                rect(x-62,z-4,124,26,pale if x==390 else colors.white)
                text(x,z+4,a,11,rust if x==249 else blue,'H',True)
        text(12,7,'FIGURE 7    Support only. The first row supplies both tight bounds in both histories.',8.8,gray)
    c.restoreState()
def render(num,rows,k,draw):
    y=H-69
    def flow(p,gap=7,pad=0,back=None,url=None):
        nonlocal y
        _,h=p.wrap(A-2*pad,800)
        y-=h+2*pad
        if draw:
            if back:
                rect(L,y,A,h+2*pad,back)
                line(L,y,L,y+h+2*pad,teal,2)
            p.drawOn(c,L+pad,y+pad)
            if url: c.linkURL(url,(L,y,L+A,y+h),relative=0)
        y-=gap*k
    i=0
    while i<len(rows):
        s=rows[i].strip();i+=1
        if not s:continue
        if s.startswith('# '):
            flow(par(s[2:],'H',32 if num==1 else 20,40 if num==1 else 27,blue),14)
        elif s.startswith('## '):
            y-=3
            flow(par(s[3:],'H',14 if num==1 else 12.4,18 if num==1 else 16,teal),5)
        elif s.startswith(':'):
            y-=4
            if draw:line(L,y,L+A,y)
            y-=6;flow(par(s[1:],'S',9,12,gray),0)
        elif s.startswith('> '):
            flow(par(s[2:],'H',11.5*k,16*k,teal),9,9,pale)
        elif s.startswith('~'):
            flow(par(s[1:],'Code',9.8*k,(13.5 if num==46 else 14)*k,blue),1.3 if num==46 else (4.5 if num in [41,42,43] else 1.5))
        elif s.startswith('@'):
            h={'window':148,'chain':90,'quadrants':175,'tree':109,'cuts':110,'history':125,'responses':146,'noise':135}[s[1:]]
            y-=h+3
            if draw:diagram(s[1:],y,h)
            y-=9
        elif s.startswith('|'):
            rs=[s]
            while i<len(rows) and rows[i].startswith('|'):
                rs.append(rows[i]);i+=1
            raw=[[v.strip() for v in row.strip('|').split('|')] for row in rs]
            ww={2:[.30,.70],3:[.29,.32,.39],4:[.24,.21,.22,.33],5:[.34,.09,.21,.21,.15]}[len(raw[0])]
            if raw[0][0] in ('DR','Stage','Milestone','Record') and len(raw[0])==2:ww=[.18,.82]
            if num==39:ww=[.18,.82]
            if num==19:ww=[.31,.29,.17,.23]
            if num==5:ww=[.18,.20,.21,.41]
            if not all(len(row)==len(ww) for row in raw):raise ValueError((num,raw[0]))
            tab=Table([[par(v,'H' if j==0 else 'S',10*k,13.5*k,colors.white if j==0 else ink) for v in row] for j,row in enumerate(raw)],colWidths=[w*A for w in ww])
            tab.setStyle(TableStyle([('VALIGN',(0,0),(-1,-1),'MIDDLE'),('BACKGROUND',(0,0),(-1,0),blue),('ROWBACKGROUNDS',(0,1),(-1,-1),[ice,colors.white]),('LINEBELOW',(0,1),(-1,-1),.3,rule),('TOPPADDING',(0,0),(-1,-1),5*k),('BOTTOMPADDING',(0,0),(-1,-1),5*k)]))
            y-=tab.wrap(A,780)[1]+2
            if draw:tab.drawOn(c,L,y)
            y-=10
        elif ' | https://' in s:
            label,u=s.split(' | ',1)
            flow(par(label,'S',10.3*k,14*k,teal),7,url=u)
        else:
            flow(par(s,'Ser',12.3*k,16.9*k,ink),9)
    return y
pages=Path('Nullivance-Foundations-R3-EN.md').read_text(encoding='utf8').strip().split('\n\n---\n\n')
for num,raw in enumerate(pages,1):
    rows=raw.splitlines()
    title=rows[0][2:]
    c.bookmarkPage(str(num));c.addOutlineEntry(title,str(num))
    text(L,H-35,'NULLIVANCE     /     MONOGRAPH R3',9,teal,'H')
    text(W-L-112,H-35,'LOGIC & RECOGNITION',9,gray,'S')
    line(L,H-46,W-L,H-46)
    line(L,45,W-L,45)
    text(L,28,'Trinh Tung Lam    /    R3 English edition    /    Lean 4',9,gray)
    text(W-L-30,28,f'{num:02} / {len(pages)}',9,teal,'H')
    for factor in ([1.07,1.04,1.02,1,.98,.96,.94,.92,.90,.88,.86,.84] if num in [1,41,42,43,46] else [1.14,1.12,1.10,1.07,1.04,1,.98,.94,.9]):
        if render(num,rows,factor,False)>54:break
    y=render(num,rows,factor,True)
    if y<53:raise ValueError((num,y))
    print(num,round(y),factor)
    c.showPage()
c.save()
