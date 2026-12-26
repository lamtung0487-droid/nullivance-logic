"""Vector figures for Nullivance v3. Run with Python 3 and ReportLab."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from pathlib import Path
import reportlab
fonts = Path(reportlab.__file__).parent / 'fonts'
for face in ('Vera','VeraBd'):
    pdfmetrics.registerFont(TTFont(face, str(fonts / (face + '.ttf'))))

ink, teal, red, pale, gray = '#18344A','#086963','#A13C29','#DFF1EE','#546B7B'
def start(name, height):
    global c
    c = Canvas(name+'.pdf', pagesize=(460,height), invariant=1, initialFontName='Vera')
    c.setTitle(name)
    c.setAuthor("Trinh Tung Lam")
def txt(x,y,s,size=10,col=ink,b=False,left=False):
    c.setFillColor(HexColor(col))
    c.setFont('VeraBd' if b else 'Vera',size*.90)
    (c.drawString if left else c.drawCentredString)(x,y,s)
def line(x,y,X,Y,col=gray,w=1):
    c.setStrokeColor(HexColor(col)); c.setLineWidth(w); c.line(x,y,X,Y)
def box(x,y,w,h,col):
    c.setFillColor(HexColor(col));c.rect(x,y,w,h,fill=1,stroke=0)
def dot(x,y,col=teal,r=4):
    c.setFillColor(HexColor(col));c.circle(x,y,r,stroke=0,fill=1)

start("four",191)
for i,j,name,bits,col in [(0,0,'Neither','00','#ECEFF2'),(1,0,'For only','10',pale),
                          (0,1,'Against only','01','#F9EBE7'),(1,1,'Both','11','#E9E4F4')]:
    x,y=50+i*92,32+j*72
    box(x,y,92,72,col)
    txt(x+46,y+55,name,11,ink,True)
    txt(x+46,y+10,bits)
line(50,32,234,32);line(50,32,50,176)
line(142,32,142,176);line(50,104,234,104)
for x,s in [(50,'0'),(142,'0.5'),(234,'1')]:txt(x,19,s,9)
for y,s in [(32,'0'),(104,'0.5'),(176,'1')]:txt(38,y-3,s,9)
txt(142,4,'Support for (t)',10,teal,True)
c.saveState();c.translate(16,104);c.rotate(90);txt(0,0,'Support against (f)',10,teal,True);c.restoreState()
for x,y,lbl,desc,col,Y in [(.8,.7,'A   (0.8, 0.7)','Both channels pass.',red,154),(.5,.2,'B   (0.5, 0.2)','Equality counts as a pass.',teal,103),(.2,.3,'C   (0.2, 0.3)','Neither channel passes.',ink,52)]:
    X=50+x*184; Z=32+y*144; dot(X,Z,col);txt(X+10,Z-3,lbl[0],10,col,True)
    txt(265,Y,lbl,11,col,True,True);txt(265,Y-16,desc,10,ink,False,True)
c.save()

start("patterns",175)
for base,title,states in [(44,'A   Lost correlation',[(0,1),(1,0)]),(290,'B   Exact at this cut',[(.15,.29),(.3,.12),(.76,.84),(.9,.72)])]:
    txt(base+60,161,title,11,ink,True)
    xx,yy=zip(*states);a,b,d,e=min(xx),min(yy),max(xx),max(yy)
    box(base,25,120,120,'#F4F7F8');box(base+a*120,25+b*120,120*(d-a),120*(e-b),pale)
    for u in [0,.5,1]:
        X=base+u*120;Y=25+u*120
        line(X,25,X,145,'#9DB2BC',.7);line(base,Y,base+120,Y,'#9DB2BC',.7)
        txt(X,10,str(u),8);txt(base-13,Y-3,str(u),8)
    for x,y,l in [(a,b,'L'),(d,e,'U')]:
        X=base+120*x;Y=25+120*y
        box(X-3,Y-3,6,6,red);txt(X-10 if l=='L' and base>44 else X+10,Y-4,l,9,red,True)
    for x,y in states: dot(base+120*x,25+120*y)
c.save()

start("limits",177)
for x,heading in [(40,'A   Upper limits on intensity'),(280,'B   Lower bounds on support')]:
    txt(x+78,159,heading,10,ink,True)
    for v,s in [(0,'0'),(.5,'0.5'),(1,'1')]:
        line(x,28+112*v,x+156,28+112*v,'#B6C9D0',.65)
        txt(x-11,25+112*v,s,8)
    for k in range(1,9):txt(x+20*(k-1)+8,15,str(k),8)
    txt(x+78,2,'Observation number',9,gray)
for k in range(1,9):
    X=48+20*(k-1)
    line(X,28,X,28+112/k,teal,2)
    dot(X,28+112/k,teal,3)
    Y=28+112*(.5-1/(2*k))
    line(X+240,Y,X+240,117,teal,2)
    dot(X+240,Y,teal,3)
line(40,28,196,28,red,1.6);line(280,84,436,84,red,1.6)
c.save()

start("intervals",161)
for x,t,spans in [(50,'A   Jointly feasible',[(10,70),(40,80),(40,70)]),(286,'B   Infeasible',[(10,35),(60,80)])]:
    txt(x+72,146,t,11,ink,True)
    for v in range(0,101,20):
        X=x+v*1.45
        line(X,27,X,132,'#CBD9DE',.6);txt(X,14,str(v),8)
    for i,(a,b) in enumerate(spans):
        y=112-i*36;co=teal if i==2 else ink
        txt(x-24,y-3,('Row 0','Row 1','Joint')[i],9,co,True)
        line(x+a*1.45,y,x+b*1.45,y,co,4)
        for end in (a,b):
            X=x+end*1.45; dot(X,y,co,3);txt(X,y+8,str(end),9,co)
txt(262,37,'Joint',9,red,True);txt(355,37,'Empty: 60 > 35',10,red,True)
c.save()

start('history',149)
for x,l in [(110,'Row 0'),(214,'Row 1'),(318,'Intersection')]:
    txt(x,131,l,10,ink,True)
for i,n in enumerate([30,35]):
    y=92-i*43
    txt(27,y+1,('A','B')[i],12,ink,True)
    for X,s in [(110,'40   0   60   100'),(214,str(n)+'   0   80   100'),(318,'[40,60] x [0,100]')]:
        box(X-47,y-10,94,29,pale if X==318 else '#EFF3F6')
        txt(X,y,s,10,red if X==214 else ink,True)
    line(368,y+4,382,75,teal,1.5)
box(382,55,77,42,teal)
txt(420,79,'Same',10,'#FFFFFF',True);txt(420,65,'snapshot',10,'#FFFFFF',True)
txt(230,12,'Independent comparison: row 1, offset 0.  The saved state does not encode this byte.',10,ink)
c.save()
