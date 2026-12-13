import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A quartic inequality for a block in the Wagner graph
The constants cover both the exact and perturbed branches. The conclusion uses
the stricter rational upper bound 0.707107 for 1 / √2.
-/
namespace KissingWagner
noncomputable section
set_option maxHeartbeats 1600000

def h (x : ℝ) := x^4 - x^2/4
def lo : ℝ := 6458/10000
def hi : ℝ := 98412/100000
def cap : ℝ := 74974/100000
def lam : ℝ := 15751/10000
def rt : ℝ := 707107/1000000
def F (x y z : ℝ) := h x + h y + h (1-z) + lam*((2-z)*rt+z-x-y)
def mix (t a b : ℝ) := (1-t)*a+t*b

lemma hmix {a b t : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b)
    (ht : 0 ≤ t) (hu : t ≤ 1) : h (mix t a b) ≤ mix t (h a) (h b) := by
  have ha' : 0 ≤ a := by linarith
  have hb' : 0 ≤ b := by linarith
  have hm : 0 ≤ mix t a b := add_nonneg (mul_nonneg (by linarith) ha') (mul_nonneg ht hb')
  have hp : 0 ≤ a^2+a*b+b^2+(a+b)*mix t a b+(mix t a b)^2-1/4 := by
    nlinarith [mul_nonneg (add_nonneg ha' hb') hm, mul_nonneg ha' hb']
  have hq := mul_nonneg (mul_nonneg (mul_nonneg ht (show 0 ≤ 1-t by linarith))
    (sq_nonneg (a-b))) hp
  unfold h mix at *
  linarith only [hq]

lemma fmix {a b c x y z t : ℝ}
    (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) (hc : c ≤ 1/2)
    (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) (hz : z ≤ 1/2)
    (h1 : F a b c < cap) (h2 : F x y z < cap)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    F (mix t a x) (mix t b y) (mix t c z) < cap := by
  have hh : mix t (F a b c) (F x y z) < cap := by
    unfold mix
    rcases lt_or_eq_of_le hu with hl|hl
    · nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr h1),
        mul_nonneg ht (sub_nonneg.mpr h2.le)]
    · rw [hl]; simpa
  have p := hmix ha hx ht hu
  have q := hmix hb hy ht hu
  have r := hmix (show 1/2 ≤ 1-c by linarith) (show 1/2 ≤ 1-z by linarith) ht hu
  rw [show mix t (1-c) (1-z) = 1-mix t c z by unfold mix; ring] at r
  unfold F at hh ⊢
  unfold mix at *
  linarith only [p,q,r,hh]

lemma between {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = mix t a b := by
  rcases eq_or_lt_of_le (ha.trans hb) with h|h
  · exact ⟨0,le_rfl,by norm_num,by unfold mix; linarith⟩
  have p := sub_pos.mpr h
  refine ⟨(x-a)/(b-a), div_nonneg (sub_nonneg.mpr ha) p.le,
    (div_le_iff₀ p).2 (by linarith), ?_⟩
  have q := div_mul_cancel₀ (x-a) (ne_of_gt p)
  unfold mix
  linarith only [q]

def ends (a b : ℝ) := F a b ((a+b-1)/2) < cap ∧ F a b (1/2) < cap

lemma mixEnds {a b x y t : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) (hc : a+b ≤ 2)
    (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) (hz : x+y ≤ 2)
    (h1 : ends a b) (h2 : ends x y) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ends (mix t a x) (mix t b y) := by
  constructor
  · rw [show (mix t a x+mix t b y-1)/2 = mix t ((a+b-1)/2) ((x+y-1)/2)
      by unfold mix; ring]
    exact fmix ha hb (by linarith) hx hy (by linarith) h1.1 h2.1 ht hu
  · have p := fmix ha hb le_rfl hx hy le_rfl h1.2 h2.2 ht hu
    rwa [show mix t (1/2) (1/2) = 1/2 by unfold mix; ring] at p

lemma corners {x y r : ℝ} (hx : lo ≤ x) (hx' : x ≤ hi) (hy : lo ≤ y) (hy' : y ≤ hi)
    (hr : (x+y-1)/2 ≤ r) (hr' : r ≤ 1/2) : F x y r < cap := by
  have ll : ends lo lo := by norm_num [ends,F,h,lo,hi,lam,rt,cap]
  have lh : ends lo hi := by norm_num [ends,F,h,lo,hi,lam,rt,cap]
  have hl : ends hi lo := by norm_num [ends,F,h,lo,hi,lam,rt,cap]
  have hh : ends hi hi := by norm_num [ends,F,h,lo,hi,lam,rt,cap]
  obtain ⟨u,hu,hu',eu⟩ := between hx hx'
  obtain ⟨v,hv,hv',ev⟩ := between hy hy'
  obtain ⟨w,hw,hw',ew⟩ := between hr hr'
  have h1 : (1:ℝ)/2 ≤ lo := by norm_num [lo]
  have h2 : lo ≤ hi := by norm_num [lo,hi]
  have h3 : hi ≤ 1 := by norm_num [hi]
  have p := mixEnds h1 h1 (by linarith) h1 (h1.trans h2) (by linarith) ll lh hv hv'
  have q := mixEnds (h1.trans h2) h1 (by linarith) (h1.trans h2) (h1.trans h2)
    (by linarith) hl hh hv hv'
  rw [←ev,show mix v lo lo = lo by unfold mix; ring] at p
  rw [←ev,show mix v hi hi = hi by unfold mix; ring] at q
  have t := mixEnds h1 (h1.trans hy) (by linarith) (h1.trans h2) (h1.trans hy)
    (by linarith) p q hu hu'
  rw [←eu,show mix u y y = y by unfold mix; ring] at t
  have f := fmix (h1.trans hx) (h1.trans hy) (by linarith) (h1.trans hx) (h1.trans hy)
    le_rfl t.1 t.2 hw hw'
  rwa [←ew,show mix w x x = x by unfold mix; ring,show mix w y y = y by unfold mix; ring] at f

def poly (z p : ℝ) := 3/2-(7/2+lam*rt)*z+(23/4)*(z^2-2*p)-
    4*(z^3-3*p*z)+z^4-4*p*z^2+2*p^2

lemma expand (s t : ℝ) : h (1-s)+h (1-t)-lam*rt*(s+t) = poly (s+t) (s*t) := by
  unfold h poly
  ring

lemma mono {r z : ℝ} (hr : 0 ≤ r) (hz : 2*r ≤ z) (hu : z ≤ 1) :
    poly z (r^2) ≤ poly (2*r) (r^2) := by
  let p := 1-z
  let q := z-2*r
  have hp : 0 ≤ p := by unfold p; linarith
  have hq : 0 ≤ q := by unfold q; linarith
  have hc : 0 ≤ lam*rt-1-(p+q/2)/2+3*(p^2+p*q+q^2/3) := by
    unfold lam rt
    nlinarith [sq_nonneg (p-1/12), sq_nonneg (q-1/8), mul_nonneg hp hq]
  have hd : 0 ≤
      2*(p^3+3*p^2*q/2+p*q^2+q^3/4)+
      q*((1+2*p)*(2*r+q/3)+2*q*(4*r/6+q/12)) := by positivity
  apply sub_nonneg.mp
  convert mul_nonneg hq (add_nonneg hc hd) using 1 <;> first | rfl | (unfold poly p q; ring)

/-- The estimate for one of the four blocks. The variables s and t are one plus
the two opposite inner products. The paired adjacent magnitudes are x and y. -/
theorem block {x y s t r : ℝ}
    (hx : lo ≤ x) (hx' : x ≤ hi) (hy : lo ≤ y) (hy' : y ≤ hi)
    (hr : (x+y-1)/2 ≤ r) (hr' : r ≤ 1/2)
    (h0 : 0 ≤ r) (he : s*t=r^2) (hs : 0 ≤ s+t) (hz : s+t ≤ 1) :
    h x+h y+(h (1-s)+h (1-t))/2 <
      cap+lam*(x+y-r-rt*(2-(s+t)/2)) := by
  have hz' : 2*r ≤ s+t := by
    nlinarith [sq_nonneg (s-t)]
  have m := mono h0 hz' hz
  have u := expand s t
  rw [he] at u
  have v := expand r r
  rw [←sq,←two_mul r] at v
  have f := corners hx hx' hy hy' hr hr'
  unfold F at f
  linarith only [m,u,v,f]

end
end KissingWagner
#print axioms KissingWagner.block
