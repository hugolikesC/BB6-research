import old.Fresh00
import old.Fresh01
import old.Fresh02
import old.Fresh03
import old.Fresh04
import old.Fresh05
import old.Fresh06
import old.Fresh07
import old.Fresh08
import old.Fresh09
import old.Fresh10
import old.Fresh11
import old.Later00
import old.Later01
import old.Later02
import old.Later03
import old.Later04
import old.Later05
import old.Later06
import old.Later07
import old.Later08
import old.Later09
import old.Later10
import old.Later11
import old.Later12
import old.Later13
import old.Later14
import old.Later15

namespace Check125.WarmTrace
open Bell295 Bell295.Writer Bell295.WarmReader
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 200000
set_option exponentiation.threshold 16384
local infixr:61 " ⋄ " => Trace.trans
local infixr:61 " ○ " => Tail.trans

def numbers : List Nat := (((Fresh00.vs ++
  (Fresh01.vs ++
  Fresh02.vs)) ++
  (Fresh03.vs ++
  (Fresh04.vs ++
  Fresh05.vs))) ++
  ((Fresh06.vs ++
  (Fresh07.vs ++
  Fresh08.vs)) ++
  (Fresh09.vs ++
  (Fresh10.vs ++
  Fresh11.vs))))

theorem produced : Trace initialFront Fresh11.p1 4317 numbers :=
  (((Fresh00.ok ⋄
  (Fresh01.ok ⋄
  Fresh02.ok)) ⋄
  (Fresh03.ok ⋄
  (Fresh04.ok ⋄
  Fresh05.ok))) ⋄
  ((Fresh06.ok ⋄
  (Fresh07.ok ⋄
  Fresh08.ok)) ⋄
  (Fresh09.ok ⋄
  (Fresh10.ok ⋄
  Fresh11.ok))))

theorem remaining : Tail Fresh11.p1 Later15.p2 5932 :=
  ((((Later00.ok ○
  Later01.ok) ○
  (Later02.ok ○
  Later03.ok)) ○
  ((Later04.ok ○
  Later05.ok) ○
  (Later06.ok ○
  Later07.ok))) ○
  (((Later08.ok ○
  Later09.ok) ○
  (Later10.ok ○
  Later11.ok)) ○
  ((Later12.ok ○
  Later13.ok) ○
  (Later14.ok ○
  Later15.ok))))

theorem front_ok : ∃ tail, anchor.cfg.Q = 6068 :: (numbers ++ tail) :=
  old_front produced remaining rfl

#print axioms front_ok
end Check125.WarmTrace
