import writer.Warm

/-! The compressed writer from a deterministic exact prefix.
The live queue is represented by its old, explicit front and a sum parity.
The appended tail is never inspected again by this producer. -/
namespace Bell295.Writer
set_option autoImplicit false

def margin : Nat := 2^840
def anchor : Warm := (warm 1546).getD Warm.start
def warmOutputs : List Nat := anchor.rev.reverse
def baseSum : Nat := 663053470993803449867672562076969011431114555231187037263610553836806792883681123256329308125651929616409199984394611245473731118320854646897114162636233307784434580527769089319791011703360742432366826555798024360075623640679514869903490810131437554514954755156798037295147031555356946538373354431295572344643778244310649618864462984648147401550050436996407442191005305215794717126834577372047699968114712247516028407021118818310162536804124270257299960261324544187171800983509306138568913748694972377318410619761944543513448423732113670756306735825176399552064389896678996745944519898908655642306482744678240415196846472475704283816840813189963171136448518377708963353709147622897155288941143886170593163628142744842735799445695221358577235505078476758815874392550305594320733404772168379810148719215060341763908668714614904066001253193360210165787799383560328452407947406556601704029451631607943494517053812235170871773498760393104376519420403996659561771350830911127189529517452369278083697330223266754309523997407990607223912154405136812710080886466993202918516621342020576476709095516117468191523756267184995836658071598553714741996535891876956565643749563947475280074249933690638929987407410918613756198156136831260649639432970861103800039713369109818669082913722298426302807095882750965227963932220868697125678991270666301330154406385872886468965331707976809566564546442099418789

structure Control where
  n : Nat
  a : Nat
  b : Nat
  x : Nat
  p : Nat
  front : List Nat
  deriving Repr

def initial : Control := ⟨14,985,1595,1272,1,anchor.cfg.Q⟩

def Control.next (s : Control) : Option (Control × List Batch) :=
  let a := s.a
  let b := s.b
  let z := 2*b+a+4
  let p := s.p
  let x := s.x
  let g := (a+b+1)%2
  if 16*z ≤ margin then
    if b+2 ≤ x ∧ x ≤ margin then
      some (⟨s.n+1,b,a+b+2,x-b-1,(x+1)%2,s.front⟩, [.one 1 ((p+x+1)%2)])
    else if 2 ≤ x ∧ x+2 ≤ b then
      let k := (b-x)/2
      some ({ s with x := x+2+2*k, p := (x+a)%2 },
            [.one 2 ((p+b+x+1)%2),.one 1 g,.pairs k g])
    else match s.front with
      | [] => none
      | v::vs =>
        if x=b+1 ∧ v ≤ margin then
          some ({ s with x := v+b+3, p := (z+v)%2, front := vs }, [.one 1 ((p+z)%2)])
        else if x=1 then
          let r := { s with x := 2, p := a%2, front := (v+1)::vs }
          if v<b then
            some (r,[.one 2 ((p+b)%2),.one 1 g])
          else if b+2 ≤ v ∧ v+2 ≤ z then
            some (r,[.one 1 p,.one 2 ((a+1)%2)])
          else if z+1 ≤ v ∧ v+2 ≤ 2*z then
            some ({ r with x := 4 },[.one 1 p,.one 1 ((b+1)%2),.one 3 1,.one 1 g])
          else none
        else none
  else none

def produce : Nat → Control → Option (List Batch)
 | 0,_ => some []
 | k+1,s => do
   let (t,bs) ← s.next
   let rest ← produce k t
   return bs ++ rest

def runs : List Batch := (produce 3421 initial).getD []

end Bell295.Writer
