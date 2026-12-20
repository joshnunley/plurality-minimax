import VoteTriangle
import VoteMixedCost

open Finset Function
noncomputable section
namespace Votes.Caps

abbrev Fn := ℝ → ℝ
def prod2 (a : ℝ) (f g : Fn) : Plane := fun s t => a*(f s*g t)

theorem prod2_cont (a : ℝ) {f g : Fn} (hf : Continuous f) (hg : Continuous g) :
    Continuous (uncurry (prod2 a f g)) :=
  continuous_const.mul ((hf.comp continuous_fst).mul (hg.comp continuous_snd))

theorem prod2_int (a : ℝ) (f g : Fn) :
    square (prod2 a f g) = a * (avg f * avg g) := by
  unfold prod2
  rw [square_left,square_mul]

def oneT (f : Fn) : Fn := fun t => t * f t
def oneB (f : Fn) : Fn := fun t => (1-t) * f t
def twoT (f : Fn) : Fn := fun t => t^2 * f t
def twoB (f : Fn) : Fn := fun t => t*(1-t) * f t

theorem PolyNN.ct {f : Fn} (h : PolyNN f) : Continuous (oneT f) :=
  continuous_id.mul h.cont
theorem PolyNN.cb {f : Fn} (h : PolyNN f) : Continuous (oneB f) :=
  (continuous_const.sub continuous_id).mul h.cont
theorem PolyNN.ctt {f : Fn} (h : PolyNN f) : Continuous (twoT f) :=
  (continuous_id.pow _).mul h.cont
theorem PolyNN.ctb {f : Fn} (h : PolyNN f) : Continuous (twoB f) :=
  (continuous_id.mul (continuous_const.sub continuous_id)).mul h.cont

def mixcost (a c : ℝ) (X U Y V : Fn) : Plane := fun s t =>
  prod2 a (twoT X) (oneB Y) s t + prod2 c (twoB U) (oneT V) s t

def mixpay (a c : ℝ) (X U Y V : Fn) : Plane := fun s t =>
  prod2 a (oneT X) (twoB Y) s t + prod2 c (oneB U) (twoT V) s t

variable {X U Y V : Fn}

theorem mixcost_cont (a c : ℝ) (hx : PolyNN X) (hu : PolyNN U) (hy : PolyNN Y)
    (hv : PolyNN V) : Continuous (uncurry (mixcost a c X U Y V)) :=
  (prod2_cont a hx.ctt hy.cb).add (prod2_cont c hu.ctb hv.ct)

theorem mixpay_cont (a c : ℝ) (hx : PolyNN X) (hu : PolyNN U) (hy : PolyNN Y)
    (hv : PolyNN V) : Continuous (uncurry (mixpay a c X U Y V)) :=
  (prod2_cont a hx.ct hy.ctb).add (prod2_cont c hu.cb hv.ctt)

theorem mixcost_eq (a c s t : ℝ) (X U Y V : Fn) :
    mixcost a c X U Y V s t = cost a c s t (X s * Y t) (U s * V t) := by
  unfold mixcost cost prod2 twoT oneB twoB oneT;ring

theorem mixpay_eq (a c s t : ℝ) (X U Y V : Fn) :
    mixpay a c X U Y V s t = pay a c s t (X s * Y t) (U s * V t) := by
  unfold mixpay pay prod2 oneT twoB oneB twoT;ring

theorem mixcost_int (a c : ℝ) (hx : PolyNN X) (hu : PolyNN U) (hy : PolyNN Y)
    (hv : PolyNN V) :
    square (mixcost a c X U Y V) = a * (TT X * B Y) + c * (TB U * T V) := by
  unfold mixcost
  rw [square_add (prod2_cont a hx.ctt hy.cb) (prod2_cont c hu.ctb hv.ct),
    prod2_int,prod2_int]
  rfl

theorem mixpay_int (a c : ℝ) (hx : PolyNN X) (hu : PolyNN U) (hy : PolyNN Y)
    (hv : PolyNN V) :
    square (mixpay a c X U Y V) = a * (T X * TB Y) + c * (B U * TT V) := by
  unfold mixpay
  rw [square_add (prod2_cont a hx.ct hy.ctb) (prod2_cont c hu.cb hv.ctt),
    prod2_int,prod2_int]
  rfl

end Votes.Caps
#print axioms Votes.Caps.mixcost_int
#print axioms Votes.Caps.mixpay_int

