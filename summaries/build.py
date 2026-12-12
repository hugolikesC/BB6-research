"""Validate text lengths, then write a standalone reader and deterministic bundles."""
from pathlib import Path
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import hashlib,html,json,re,unicodedata
root=Path(__file__).resolve().parent
if not __debug__:raise SystemExit('Assertions required')
paths=sorted(root.glob('[0-9][0-9]-*.txt'))
titles=[
'The first halt for line 295','A second start on line 125','Line 400 runs forever',
'A halting proof for line 135','Canceling whole tape sweeps','The record holder’s exact clock',
'Antihydra and the parity balance','Counting the final ones','Searching near the record holder',
'Two-counter machines','Trillion-return searches','Accounting for the machine space',
'The hidden binary countdown','Reusing tape calculations','Repeated sweeps on 88 machines','Three bits of two exact clocks','Antihydra’s parity patterns','Checking 112 full tapes','Matching digits in the time per marked cell']
tags=['Halting proof','Halting proof','Nonhalting proof','Computer-assisted proof','Acceleration','Record analysis','Arithmetic','Score analysis','Enumeration','Obstruction','Finite searches','Coverage','Acceleration','Acceleration','Acceleration','Integer calculation','Mathematical proof','Acceleration','Time and score']
assert len(paths)==len(titles)==len(tags)
rows=[];digest=[]
for i,(p,title,tag) in enumerate(zip(paths,titles,tags),1):
    b=p.read_bytes();s=b.decode('utf8')
    assert int(p.name[:2])==i and s.strip()==s
    assert len(s)==4000 and len(s.encode('utf-16-le'))==8000 and unicodedata.normalize('NFC',s)==s
    assert '\r' not in s and all(t.rstrip()==t for t in s.splitlines())
    assert ';' not in s and ':' not in s
    assert str(Path.home().resolve()) + '/' not in s and 'thread'+'s/' not in s
    rows.append((s,title,tag,p.name));digest.append(f'{hashlib.sha256(b).hexdigest()}  {p.name}')
(root/'checksums.sha256').write_text('\n'.join(digest)+'\n')
(root/'all.txt').write_text('\n\n'.join(s for s,*_ in rows))
toc=['# Six-state Busy Beaver findings','',
     f'**{len(rows)} summaries of 4,000 characters each.** The count includes each title, spaces and internal line breaks. Every individual UTF-8 text file has exactly 4,000 Unicode code points and 4,000 UTF-16 code units. Each file ends on its final punctuation. The combined file inserts two line breaks between entries.','',
     '[All summaries in one text file](all.txt) · [Download individual files in a ZIP](BB6-summaries.zip) · [Standalone reader source](reader.html) · [Research report](../REPORT.md)','',
     'The evidence ranges from formal blank-tape verdicts to finite searches and working mathematical arguments. Exact BB(6) and the maximum score remain unresolved. These summaries describe local results relative to the November list. They make no claim of publication priority.','',
     '| No. | Topic | Type |','|---:|---|---|']
toc += [f'| {i:02d} | [{t}]({p}) | {tag} |' for i,(_,t,tag,p) in enumerate(rows,1)]
toc+=['','Run `python3 summaries/build.py` from the repository root to check the lengths and reproduce the reader and bundles. The reader works offline. Open the saved HTML file in a browser to select or copy one entry at a time.']
(root/'README.md').write_text('\n'.join(toc)+'\n')
page="""<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>Six-state Busy Beaver | Research summaries</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f8f7f3;color:#242c30;font:16px/1.55 system-ui,-apple-system,sans-serif}
main{width:min(1250px,94vw);margin:auto;padding:2rem 0 5rem}header{border-bottom:1px solid #b8c3c0;display:flex;align-items:baseline;justify-content:space-between;gap:1rem;padding:.75rem 0 1.4rem}
h1,h2{font-family:Georgia,serif;line-height:1.13;letter-spacing:-.02em;margin:0;font-weight:500}
h1{font-size:clamp(27px,4vw,49px)}h2{font-size:clamp(26px,3vw,40px);margin:1rem 0 2rem}
small,header span{font:600 12px/1.5 system-ui;text-transform:uppercase;letter-spacing:.09em;color:#246154}
#grid{display:grid;grid-template-columns:minmax(245px,29%) minmax(0,1fr);gap:5.5%;padding-top:2rem}
aside{align-self:start;position:sticky;top:1rem;max-height:96vh;overflow:auto}nav{display:grid;gap:4px}button{font:inherit;cursor:pointer;border:0;color:inherit;background:transparent;text-align:left}
nav button{display:grid;grid-template-columns:29px 1fr;font-size:14px;line-height:1.35;padding:10px;border-radius:6px;}
nav i{font:13px/1.4 ui-monospace,monospace;opacity:.72}nav button:hover{background:#e4e9e3}nav button[aria-current=true],#copy{background:#164e45;color:#fff}
article{max-width:775px}#bar{display:flex;align-items:center;justify-content:space-between;gap:1rem}
#copy{padding:.65rem 1.2rem;border-radius:6px;font-size:14px;font-weight:600;white-space:nowrap}#prose{font:19px/1.65 Georgia,serif;white-space:pre-wrap;overflow-wrap:anywhere}p{font-size:13px;color:#515c5d}
select{display:none;width:100%;border:1px solid #b5c6c0;background:white;padding:10px;font-size:16px}
@media(max-width:760px){main{padding-top:.6rem;width:90vw}header{display:block}#grid{display:block;padding-top:1rem}aside{position:static;margin-bottom:1.5rem}aside p,nav{display:none}select{display:block}#prose{font-size:18px}}
@media print{header,aside,#copy{display:none}#grid{display:block}#prose{font-size:12pt}}
</style>
<main><header><h1>Six-state Busy Beaver</h1><span>Research notes · December 2026</span></header>
<section id="grid"><aside><nav aria-label="Summaries"></nav><select aria-label="Choose a summary"></select><p>Each selection contains 4,000 characters, including the title. The exact maximum remains open.</p></aside>
<article><div id="bar"><small id="detail"></small><button id="copy">Copy text</button></div><h2></h2><div id="prose"></div></article></section></main>
<script>
const data=@@DATA@@;
const el=s=>document.querySelector(s),menu=el('nav'),sel=el('select'),copy=el('#copy');
let current=0;
data.forEach(([s,t],i)=>{let b=document.createElement('button'),n=document.createElement('i');
n.textContent=String(i+1).padStart(2,'0');b.append(n,document.createTextNode(t));
b.onclick=()=>openPart(i);menu.append(b);sel.add(new Option(n.textContent+' · '+t,i))});
function openPart(i){current=i;let [s,t,tag]=data[i],k=s.indexOf('\\n');
el('h2').textContent=s.slice(0,k).replace(/^\\d+\\. /,'');el('#prose').textContent=s.slice(k).trimStart();
copy.textContent='Copy text';el('#detail').textContent=tag+' · '+s.length.toLocaleString('en-US')+' characters';
[...menu.children].forEach((x,j)=>x.setAttribute('aria-current',i===j?'true':'false'));sel.value=i;window.scrollTo(0,0)}
sel.onchange=()=>openPart(+sel.value);
copy.onclick=async()=>{let s=data[current][0];try{await navigator.clipboard.writeText(s);copy.textContent='Copied'}catch{
let input=document.createElement('textarea');input.value=s;input.setAttribute('readonly','');input.style.position='fixed';input.style.left='0';input.style.top='0';document.body.append(input);input.select();
if(document.execCommand('copy')){input.remove();copy.textContent='Copied'}else{input.style.width='100%';input.style.height='8rem';copy.textContent='Copy selection'}}};
openPart(0)
</script></html>"""
page=page.replace('@@DATA@@',json.dumps(rows,ensure_ascii=False).replace('<','\\u003c'))
(root/'reader.html').write_text(page)
zpath=root/'BB6-summaries.zip'
with ZipFile(zpath,'w') as z:
    for p in [*paths,root/'checksums.sha256',root/'reader.html',root/'all.txt']:
        info=ZipInfo(p.name,(2026,12,12,0,0,0));info.compress_type=ZIP_DEFLATED
        z.writestr(info,p.read_bytes())
with ZipFile(zpath) as z:
    assert z.testzip() is None
    assert all(z.read(p.name)==p.read_bytes() for p in paths)
assert json.loads(page.split('const data=',1)[1].split(';\nconst el=',1)[0])==[list(row) for row in rows]
print('PASS',len(rows),'summaries of 4,000 characters each, plus checked offline reader and ZIP.')
