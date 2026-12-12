import Geo295
import Fast295

/-!
Calibration at level 5000. `shift j` gives an integer translation for a
Fibonacci difference, with j=0 denoting a single Fibonacci value.
All calculations use directed integer inequalities checked by the kernel.
-/
namespace Check295.Arith
set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

def prec : Nat := 2^2240
theorem prec_eq : (prec:Int) = P := by decide +kernel

def D (b : Nat) : Int :=
  if b=1 then 0 else if b=2 then D3 else D7

def last : Int := 440994071169419133172759127542605894024464206496227871202128432286424292819845564001768069974067026984683371585245985694538334091555383798971192595960975355401895490392240516897469924635153800968875782976824459221497200049197688512966908777893545996347729739018404755906422859452591640123995551595410222673061184750413369130903694700153813421972886095548547361014645900357145458223323249085915933397379105561990394569059851727963328446242534870583815615593938183861680184688404041022034886951525638550170214240268510826444902048542275262139646879632105509911384789371901324293241090905561140612930155516182879447753044656496712105037783730711868536901884940664690470132353435

def shift : Nat → Int
 | 0 => -A
 | 1 => -A-M
 | 2 => -A+M
 | 3 => -A+M+P
 | 4 => 2*M
 | _ => last

def baseLo (j : Nat) := (5000*M+shift j-10000).toNat
def baseHi (j : Nat) := (5000*M+shift j+10000).toNat

def r : Nat := 832161251608476624177768698878375504611390927568803587855286821814091901766465593722780779588560178590017879015774122287224274484325633014177727262742166837884773863266524263694609715253932631923100340348278454581814194094053078449633942962573524337666973070628398389517825493264841381708260625327219541065567645134387770826564612860590198410225007636319728025709324241524182074738597875625114895823162791429323011555361567993419224324993695039279172972578384226267421748301364058533262759288969521025376299486315108303421027495586327166909496661436776527395117530084967076498450727407803603257617148213458097080644968344659380839520351706708656821994450258780137510262794419093460020045821157464087234537
def s : Nat := r+1
def d : Nat := 2^2341

theorem r_fit : Fits r d prec M.toNat (M.toNat+1) := by
  exact certify 2240 (2^2496) r d 0 1 M.toNat (M.toNat+1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s_fit : Fits s d prec M.toNat (M.toNat+1) := by
  exact certify 2240 (2^2496) s d 0 1 M.toNat (M.toNat+1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem q_fit : Fits q 1 prec L.toNat (L.toNat+1) := by
  exact certify 2240 (2^2496) q 1 4603 4604 L.toNat (L.toNat+1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem three_fit : Fits 3 1 prec D3.toNat (D3.toNat+1) := by
  exact certify 2240 (2^2496) 3 1 1 2 D3.toNat (D3.toNat+1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seven_fit : Fits 7 1 prec D7.toNat (D7.toNat+1) := by
  exact certify 2240 (2^2496) 7 1 2 3 D7.toNat (D7.toNat+1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem start0 : Fits (S 0) 1 prec (baseLo 0) (baseHi 0) := by
  exact certify 2240 (2^2496) (S 0) 1 3470 3471 (baseLo 0) (baseHi 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem start1 : Fits (S 1) 1 prec (baseLo 1) (baseHi 1) := by
  exact certify 2240 (2^2496) (S 1) 1 3469 3470 (baseLo 1) (baseHi 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem start2 : Fits (S 2) 1 prec (baseLo 2) (baseHi 2) := by
  exact certify 2240 (2^2496) (S 2) 1 3470 3471 (baseLo 2) (baseHi 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem start3 : Fits (S 3) 1 prec (baseLo 3) (baseHi 3) := by
  exact certify 2240 (2^2496) (S 3) 1 3471 3472 (baseLo 3) (baseHi 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem start4 : Fits (S 4) 1 prec (baseLo 4) (baseHi 4) := by
  exact certify 2240 (2^2496) (S 4) 1 3472 3473 (baseLo 4) (baseHi 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem start5 : Fits (S 5) 1 prec (baseLo 5) (baseHi 5) := by
  exact certify 2240 (2^2496) (S 5) 1 3473 3474 (baseLo 5) (baseHi 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem start {j : Nat} (hj : j ≤ 5) :
    Fits (series 5000 j 0) 1 prec (baseLo j) (baseHi j) ∧
    series 5000 j 0*r ≤ series 5000 j 1*d ∧
    series 5000 j 1*d ≤ series 5000 j 0*s ∧
    (0:Int) ≤ 5000*M+shift j-10000 := by
  rw [series_0, series_1]
  have hj' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases hj' with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨start0, by decide +kernel⟩
  · exact ⟨start1, by decide +kernel⟩
  · exact ⟨start2, by decide +kernel⟩
  · exact ⟨start3, by decide +kernel⟩
  · exact ⟨start4, by decide +kernel⟩
  · exact ⟨start5, by decide +kernel⟩

end Check295.Arith
