import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A scalar obstruction for 21 squared dot products

The two positive-semidefinite moment assumptions are precisely those from the
traceless tensors of degrees two and four in dimension five.
-/
namespace KissingRows
open Finset
noncomputable section

abbrev Idx := Fin 21

def H (x : ℝ) := x^2 - x / 4

lemma H_nonpos {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/4) : H x ≤ 0 := by
  unfold H
  nlinarith

/-- Bernoulli interpolation, since the sum of the two terms is affine in each entry. -/
lemma rounding {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1/4) (k : ℤ) :
    0 ≤ -(∑ i ∈ s, H (f i)) + ((∑ i ∈ s, f i) - k/4)*((∑ i ∈ s, f i) - (k+1)/4) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    have hk : (0 : ℝ) ≤ k * ((k:ℝ)+1) := by
      rcases le_or_gt 0 k with h|h
      · have h' : (0 : ℝ) ≤ k := by exact_mod_cast h
        exact mul_nonneg h' (by linarith)
      · have h' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    simp only [sum_empty]
    nlinarith
  | @insert i s h ih =>
    have hi := hr i (mem_insert_self _ _)
    have hrest : ∀ j ∈ s, 0 ≤ f j ∧ f j ≤ 1/4 :=
      fun j hj => hr j (mem_insert_of_mem hj)
    have ha := mul_nonneg (show 0 ≤ 1-4*f i by linarith) (ih hrest k)
    have hb := mul_nonneg (show 0 ≤ 4*f i by linarith) (ih hrest (k-1))
    push_cast at hb
    simp only [sum_insert h]
    unfold H at *
    linarith only [ha,hb]

def clip (r : ℝ) : ℝ := max (-5/36) (min (5/36) (10*r/9))

lemma clip_low (r : ℝ) : -5/36 ≤ clip r := le_max_left _ _

lemma clipped (r Q : ℝ) (hn : 0 ≤ Q) (hr : 1/64 ≤ r^2+Q) :
    25/1728 ≤ 5/3 * clip r * r - 3/4 * (clip r)^2 + 25/27*Q := by
  unfold clip
  rcases le_or_gt r (-1/8) with hl|hl
  · rw [max_eq_left (min_le_of_right_le (by linarith))]
    linarith
  rcases le_or_gt (1/8) r with hu|hu
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    linarith
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  linarith

def off (y : Idx → Idx → ℝ) (i j : Idx) := if i=j then 0 else y i j

def shift (y : Idx → Idx → ℝ) (i : Idx) := (∑ j, y i j) - 33/8

def weight (y : Idx → Idx → ℝ) (G : Finset Idx) (i : Idx) :=
  if i ∈ G then clip (shift y i) else 0

def Good (y : Idx → Idx → ℝ) (G : Finset Idx) :=
  ∀ i ∈ G, ∀ j, i ≠ j → 0 ≤ y i j ∧ y i j ≤ 1/4

lemma good_off {y : Idx → Idx → ℝ} {G : Finset Idx} (hg : Good y G)
    {i : Idx} (hi : i ∈ G) (j : Idx) : 0 ≤ off y i j ∧ off y i j ≤ 1/4 := by
  unfold off
  split
  · norm_num
  · exact hg i hi j (by assumption)

lemma good_row {y : Idx → Idx → ℝ} {G : Finset Idx} (hg : Good y G)
    (hd : ∀ i, y i i = 1) {i : Idx} (hi : i ∈ G) :
    25/1728 ≤ 5/3 * weight y G i * shift y i - 3/4 * (weight y G i)^2 -
      25/27 * (∑ j, H (off y i j)) := by
  have hh := rounding univ (off y i) (fun j _ => good_off hg hi j) 12
  norm_num at hh
  have hy : (∑ j, y i j) = (∑ j, off y i j) + 1 := by
    have ha : ∀ j, y i j = off y i j + (if i=j then (1:ℝ) else 0) := by
      intro j
      unfold off
      split
      · subst j; simp [hd]
      · simp
    calc
      _ = ∑ j, (off y i j + (if i=j then (1:ℝ) else 0)) := sum_congr rfl (fun j _ => ha j)
      _ = _ := by rw [sum_add_distrib]; simp
  have hq : 0 ≤ -(∑ j, H (off y i j)) := by
    apply neg_nonneg.mpr
    exact sum_nonpos fun j _ => H_nonpos (good_off hg hi j).1 (good_off hg hi j).2
  have hr : 1/64 ≤ (shift y i)^2 + -(∑ j, H (off y i j)) := by
    unfold shift; rw [hy]
    linarith
  rw [weight,if_pos hi]
  linarith only [clipped _ _ hq hr]


def K₂ (u : ℝ) := u - 1/5
def K₄ (u : ℝ) := u^2 - 2/3*u + 1/21

def PSD (y : Idx → Idx → ℝ) (K : ℝ → ℝ) :=
  ∀ w : Idx → ℝ, 0 ≤ ∑ i, ∑ j, (w i * w j * K (y i j))

def test (u a b : ℝ) :=
  5/12 * ((1-a)*(1-b)*K₂ u) + (1+a)*(1+b)*K₄ u +
    1/28*((1/12-a)*(1/12-b)) +
    239/1296 * (5/12*K₂ u + K₄ u)

lemma test_pos {y : Idx → Idx → ℝ} (h₂ : PSD y K₂) (h₄ : PSD y K₄)
    (w : Idx → ℝ) : 0 ≤ ∑ i, ∑ j, test (y i j) (w i) (w j) := by
  have ha := h₂ (fun i => 1-w i)
  have hb := h₄ (fun i => 1+w i)
  have hc := h₂ (fun _ => 1)
  have hd := h₄ (fun _ => 1)
  simp only [one_mul] at hc hd
  have he : 0 ≤ ∑ i, ∑ j, ((1/12-w i)*(1/12-w j)) := by
    simp only [← mul_sum, ← sum_mul]
    exact mul_self_nonneg _
  simp only [← mul_sum] at he
  unfold test
  simp only [sum_add_distrib, ← mul_sum]
  linarith only [ha,hb,hc,hd,he]

def exceptionTerm (y : Idx → Idx → ℝ) (G : Finset Idx) (i j : Idx) :=
  if i ∈ G then 0 else if j ∈ G then 0 else H (off y i j)

def charge (y : Idx → Idx → ℝ) (G : Finset Idx) (i j : Idx) :=
  if i ∈ G then 25/27 * H (off y i j) else 1535/1296 * exceptionTerm y G i j

lemma low (y : Idx → Idx → ℝ) (G : Finset Idx) (i : Idx) : -5/36 ≤ weight y G i := by
  unfold weight; split
  · apply clip_low
  · norm_num

lemma charge_bound {y : Idx → Idx → ℝ} {G : Finset Idx}
    (hg : Good y G) (hs : ∀ i j, y i j = y j i) (i j : Idx) :
    ((1+weight y G i)*(1+weight y G j)+239/1296)*H (off y i j) ≤ charge y G i j := by
  have hu : 25/27 ≤ (1+weight y G i)*(1+weight y G j)+239/1296 := by
    have hi := low y G i
    have hj := low y G j
    nlinarith only [mul_nonneg (show 0 ≤ weight y G i + 5/36 by linarith)
      (show 0 ≤ weight y G j + 5/36 by linarith),hi,hj]
  by_cases hi : i ∈ G
  · rw [charge,if_pos hi]
    exact mul_le_mul_of_nonpos_right hu (H_nonpos (good_off hg hi j).1 (good_off hg hi j).2)
  by_cases hj : j ∈ G
  · have hs' : off y i j = off y j i := by
      by_cases h : i = j
      · subst j; rfl
      · simp only [off, if_neg h, if_neg (Ne.symm h), hs i j]
    have hn := H_nonpos (good_off hg hj i).1 (good_off hg hj i).2
    simp only [charge,if_neg hi,exceptionTerm,if_pos hj,mul_zero]
    rw [hs']
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hn
  · simp only [charge,hi,hj,exceptionTerm,weight,if_false]
    exact le_of_eq (by ring)

def diag (a : ℝ) := 3/4*((1+a)^2+239/1296)

def line (y : Idx → Idx → ℝ) (w : Idx → ℝ) (i j : Idx) :=
  w i*(43/336 - 5/6*y i j)

def constPart : ℝ := -143/4032 - (239/1296)/28

lemma test_le {y : Idx → Idx → ℝ} {G : Finset Idx}
    (hg : Good y G) (hs : ∀ i j, y i j = y j i) (hd : ∀ i, y i i = 1) (i j : Idx) :
    test (y i j) (weight y G i) (weight y G j) ≤
    charge y G i j + (if i = j then diag (weight y G i) else 0) +
      line y (weight y G) i j + line y (weight y G) j i + constPart := by
  have hc := charge_bound hg hs i j
  unfold test line constPart K₂ K₄
  rw [hs j i]
  unfold off H at hc
  split <;> rename_i h
  · subst j
    rw [if_pos rfl] at hc
    unfold diag
    rw [hd]
    linarith only [hc]
  · rw [if_neg h] at hc
    linarith only [hc]


def row (y : Idx → Idx → ℝ) (G : Finset Idx) (i : Idx) :=
  (∑ j, charge y G i j) + diag (weight y G i) +
  2*(∑ j, line y (weight y G) i j) + 21*constPart

lemma total_rows {y : Idx → Idx → ℝ} {G : Finset Idx} (hg : Good y G)
    (hs : ∀ i j, y i j = y j i) (hd : ∀ i, y i i = 1)
    (h₂ : PSD y K₂) (h₄ : PSD y K₄) : 0 ≤ ∑ i, row y G i := by
  have h := (test_pos h₂ h₄ (weight y G)).trans
    (sum_le_sum fun i _ => sum_le_sum fun j _ => test_le hg hs hd i j)
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [sum_comm (f := fun i j => line y (weight y G) j i)] at h
  unfold row
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith only [h]

lemma bound_row {y : Idx → Idx → ℝ} {G : Finset Idx} (hg : Good y G)
    (hd : ∀ i, y i i = 1) (i : Idx) :
    row y G i ≤ 1/192 - (if i ∈ G then 25/1728 else 0) +
      1535/1296 * (∑ j, exceptionTerm y G i j) := by
  have hl : (∑ j, line y (weight y G) i j) =
      weight y G i * (21 * (43/336) - 5/6 * (∑ j, y i j)) := by
    unfold line
    rw [← mul_sum,sum_sub_distrib, ← mul_sum]
    simp
  unfold row
  rw [hl]
  by_cases hi : i ∈ G
  · have hgood := good_row hg hd hi
    unfold shift at hgood
    simp only [charge,if_pos hi, exceptionTerm, sum_const_zero, ← mul_sum,diag,constPart]
    linarith only [hgood]
  · simp only [charge,if_neg hi, ← mul_sum,diag,constPart,weight]
    ring_nf
    exact le_rfl

/-- R counts exceptional pairs in both directions, excluding the diagonal. -/
def R (y : Idx → Idx → ℝ) (G : Finset Idx) := ∑ i, ∑ j, exceptionTerm y G i j

theorem moment_bound {y : Idx → Idx → ℝ} {G : Finset Idx} (hg : Good y G)
    (hs : ∀ i j, y i j = y j i) (hd : ∀ i, y i i = 1)
    (h₂ : PSD y K₂) (h₄ : PSD y K₄) :
    1296/1535 * (25 * (G.card : ℝ) / 1728 - 7/64) ≤ R y G := by
  have h := (total_rows hg hs hd h₂ h₄).trans (sum_le_sum fun i _ => bound_row hg hd i)
  have hm : (∑ i : Idx, if i ∈ G then (25:ℝ)/1728 else 0) = G.card * ((25:ℝ)/1728) := by
    rw [← sum_filter]
    simp
  rw [sum_add_distrib, sum_sub_distrib, hm, ← mul_sum] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  unfold R
  linarith only [h]

theorem nineteen {y : Idx → Idx → ℝ} {G : Finset Idx} (hg : Good y G)
    (hs : ∀ i j, y i j = y j i) (hd : ∀ i, y i i = 1)
    (h₂ : PSD y K₂) (h₄ : PSD y K₄) (hm : G.card = 19) :
    429/3070 ≤ R y G := by
  have h := moment_bound hg hs hd h₂ h₄
  rw [hm] at h
  norm_num at h
  exact h

theorem no_twenty_one {y : Idx → Idx → ℝ}
    (hs : ∀ i j, y i j = y j i) (hd : ∀ i, y i i = 1)
    (h₂ : PSD y K₂) (h₄ : PSD y K₄)
    (hg : ∀ i j, i ≠ j → 0 ≤ y i j ∧ y i j ≤ 1/4) : False := by
  have h := moment_bound (G := univ) (fun i _ => hg i) hs hd h₂ h₄
  have hz : R y univ = 0 := by simp [R,exceptionTerm]
  rw [hz] at h
  norm_num at h

lemma exceptional {y : Idx → Idx → ℝ} {a b : Idx} (hab : a ≠ b)
    (hs : ∀ i j, y i j = y j i) :
    R y (univ \ {a,b}) = 2 * H (y a b) := by
  let G : Finset Idx := univ \ {a,b}
  have hX (i j : Idx) :
      exceptionTerm y G i j =
        (if i=a then if j=b then H (y a b) else 0 else 0) +
        (if i=b then if j=a then H (y a b) else 0 else 0) := by
    by_cases ha : i=a
    · subst i
      by_cases hj : j=a
      · subst j; simp [G,exceptionTerm,off,H,hab]
      by_cases hk : j=b
      · subst j; simp [G,exceptionTerm,off,hab]
      simp [G,exceptionTerm,hj,hk,hab]
    by_cases hb : i=b
    · subst i
      by_cases hj : j=a
      · subst j; simp [G,exceptionTerm,off,hab,hab.symm,hs b a]
      by_cases hk : j=b
      · subst j; simp [G,exceptionTerm,off,H,hab.symm]
      simp [G,exceptionTerm,hj,hk,hab.symm]
    simp [G,exceptionTerm,ha,hb]
  change (∑ i, ∑ j, exceptionTerm y G i j) = _
  simp only [hX, sum_add_distrib]
  rw [sum_comm (f := fun i j => if i = a then if j = b then H (y a b) else 0 else 0),
      sum_comm (f := fun i j => if i = b then if j = a then H (y a b) else 0 else 0)]
  simp [two_mul]

/-- At most one incompatible pair. Its squared inner product must exceed 41739/100000. -/
theorem strong_edge {y : Idx → Idx → ℝ} {a b : Idx} (hab : a ≠ b)
    (hs : ∀ i j, y i j = y j i) (hd : ∀ i, y i i = 1)
    (h₂ : PSD y K₂) (h₄ : PSD y K₄) (hn : 0 ≤ y a b)
    (hg : ∀ i, i ≠ a → i ≠ b → ∀ j, i ≠ j → 0 ≤ y i j ∧ y i j ≤ 1/4) :
    41739/100000 < y a b := by
  have hm : (univ \ {a,b} : Finset Idx).card = 19 := by
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [hab]
  have hg' : Good y (univ \ {a,b}) := by
    intro i hi
    simp at hi
    exact hg i hi.1 hi.2
  have h := nineteen hg' hs hd h₂ h₄ hm
  rw [exceptional hab hs] at h
  unfold H at h
  by_contra! hle
  nlinarith

end
end KissingRows

namespace KissingRows
open Finset
noncomputable section

abbrev I := Fin 5
abbrev Vec := I → ℝ
abbrev Mat := I → I → ℝ
abbrev Ten := I → I → I → I → ℝ

def dot (x u : Vec) := ∑ a, x a * u a
def unit (x : Vec) := dot x x = 1
def dlt (a b : I) : ℝ := if a=b then 1 else 0
theorem dlt_symm (a b : I) : dlt a b = dlt b a := by
  by_cases h : a=b
  · subst a; rfl
  · simp [dlt,h,Ne.symm h]

def shifted (x : Vec) (r : ℝ) : Mat := fun a b => x a * x b - r*dlt a b
def prod4 (x : Vec) : Ten := fun a b c d => x a * x b * x c * x d

def lift6 (P : Mat) : Ten := fun a b c d =>
  dlt a b * P c d + dlt a c * P b d + dlt a d * P b c +
  dlt b c * P a d + dlt b d * P a c + dlt c d * P a b

def harm4 (x : Vec) : Ten := fun a b c d =>
  prod4 x a b c d - 1/9 * lift6 (shifted x (1/14)) a b c d

def cross (A B : Ten) := ∑ a, ∑ b, ∑ c, ∑ d, A a b c d * B a b c d
def cross2 (A B : Mat) := ∑ a, ∑ b, A a b * B a b
def tr (A : Ten) : Mat := fun c d => ∑ a, A a a c d

def symmetric (A : Ten) :=
  (∀ a b c d, A a b c d = A b a c d) ∧
  (∀ a b c d, A a b c d = A a c b d) ∧
  (∀ a b c d, A a b c d = A a b d c)

theorem sym_prod (x : Vec) : symmetric (prod4 x) := by
  unfold symmetric prod4
  refine ⟨?_,?_,?_⟩ <;> intros <;> ring

theorem sym_shift (x : Vec) (r : ℝ) (a b : I) : shifted x r a b = shifted x r b a := by
  unfold shifted; rw [dlt_symm a b,mul_comm (x a)]

theorem sym_harm (x : Vec) : symmetric (harm4 x) := by
  unfold symmetric harm4 lift6 prod4
  refine ⟨?_,?_,?_⟩ <;> intro a b c d
  · rw [dlt_symm a b, sym_shift x _ a b]; ring
  · rw [dlt_symm b c, sym_shift x _ b c]; ring
  · rw [dlt_symm c d, sym_shift x _ c d]; ring

theorem tr_prod (x : Vec) (hx : unit x) (c d : I) : tr (prod4 x) c d = x c * x d := by
  unfold tr prod4
  unfold unit dot at hx
  rw [← sum_mul, ← sum_mul, hx, one_mul]

theorem tr_harm (x : Vec) (hx : unit x) (c d : I) : tr (harm4 x) c d = 0 := by
  have ht : ∑ a, shifted x (1/14) a a = 9/14 := by
    unfold unit dot at hx
    simp only [shifted,dlt,if_true,sum_sub_distrib,hx]
    norm_num
  have ht' := tr_prod x hx c d
  unfold tr at *
  unfold harm4 lift6
  simp only [sum_sub_distrib, ← mul_sum, ht', sum_add_distrib, ht]
  simp only [dlt, if_true,one_mul, ite_mul,zero_mul,sum_ite_eq',mem_univ,sum_const,
    card_univ, Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [sym_shift x _ d c]
  unfold shifted dlt
  split <;> ring

theorem cross_symm (A B : Ten) : cross A B = cross B A := by
  unfold cross
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => mul_comm _ _

theorem cross_lift (A : Ten) (P : Mat) (hs : symmetric A) :
    cross A (lift6 P) = 6 * cross2 (tr A) P := by
  obtain ⟨h₁,h₂,h₃⟩ := hs
  have eq (a b c d : I) : A a b c d = A c d a b := by
    rw [h₂ a b c d,h₁ a c b d,h₃ c a b d,h₂ c a d b]
  have main : ∑ a, ∑ b, ∑ c, A a a b c * P b c = cross2 (tr A) P := by
    unfold cross2 tr
    rw [sum_comm]
    exact sum_congr rfl fun b _ => by rw [sum_comm]; simp only [sum_mul]
  unfold cross lift6
  simp only [dlt,mul_add, sum_add_distrib,mul_ite,ite_mul,one_mul,mul_zero,zero_mul,
    sum_ite_irrel,sum_const_zero,sum_ite_eq,mem_univ,if_true]
  have e₂ : ∀ a b c, A a b a c = A a a b c := fun a b c => h₂ a b a c
  have e₃ : ∀ a b c, A a b c a = A a a b c := fun a b c =>
    (h₃ a b c a).trans (e₂ a b c)
  have e₄ : ∀ a b c, A a b b c = A b b a c := fun a b c =>
    (h₁ a b b c).trans (e₂ b a c)
  have e₅ : ∀ a b c, A a b c b = A b b a c := fun a b c =>
    (h₃ a b c b).trans (e₄ a b c)
  have e₆ : ∀ a b c, A a b c c = A c c a b := fun a b c => eq a b c c
  have ha : ∑ a, ∑ b, ∑ c, A b b a c * P a c = cross2 (tr A) P := by
    rw [sum_comm]; exact main
  have hb : ∑ a, ∑ b, ∑ c, A c c a b * P a b = cross2 (tr A) P := by
    unfold cross2 tr
    simp only [sum_mul]
  have h4 : ∑ a, ∑ b, ∑ c, A a b b c * P a c = cross2 (tr A) P := by
    rw [← ha]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      by rw [e₄ a b c]
  have h5 : ∑ a, ∑ b, ∑ c, A a b c b * P a c = cross2 (tr A) P := by
    rw [← ha]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      by rw [e₅ a b c]
  have h6 : ∑ a, ∑ b, ∑ c, A a b c c * P a b = cross2 (tr A) P := by
    rw [← hb]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      by rw [e₆ a b c]
  simp only [e₂,e₃]
  rw [main,h4,h5,h6]
  ring

theorem cross_prod (x y : Vec) : cross (prod4 x) (prod4 y) = (dot x y)^4 := by
  unfold cross prod4 dot
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul]
  simp only [sq,sum_mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring

theorem cross_shift (x y : Vec) (hy : unit y) (r : ℝ) :
    cross2 (fun a b => y a * y b) (shifted x r) = (dot x y)^2 - r := by
  unfold unit dot at hy
  unfold cross2 shifted dot
  have hp : ∑ a, ∑ b, y a * y b * (x a * x b) = (∑ i, x i * y i)^2 := by
    rw [sq,sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [mul_sub, sum_sub_distrib, hp, dlt,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,
    if_true, ← sum_mul,hy,one_mul]

theorem gram_two (x y : Vec) (hx : unit x) (hy : unit y) :
    cross2 (shifted x (1/5)) (shifted y (1/5)) = K₂ ((dot x y)^2) := by
  have h0 := cross_shift x y hy (1/5)
  unfold cross2 at *
  have hz : ∑ a, shifted x (1/5) a a = 0 := by
    unfold unit dot at hx
    simp only [shifted,dlt,if_true,sum_sub_distrib,hx]
    norm_num
  have h1 : (∑ a, ∑ b, shifted x (1/5) a b * (y a * y b)) = (dot x y)^2 - 1/5 := by
    rw [← h0]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_comm _ _
  have h2 : (∑ a, ∑ b, shifted x (1/5) a b * (1/5 * dlt a b)) = 0 := by
    simp only [dlt,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true, ← sum_mul,hz,zero_mul]
  have hstep : ∀ a b, shifted y (1/5) a b = y a * y b - 1/5 * dlt a b := by intros; rfl
  simp only [hstep,mul_sub,sum_sub_distrib,h1,h2,sub_zero,K₂]

theorem cross_diff (A : Ten) (x : Vec) :
    cross A (harm4 x) = cross A (prod4 x) - 1/9 * cross A (lift6 (shifted x (1/14))) := by
  unfold cross harm4
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring

theorem gram_four (x y : Vec) (hx : unit x) (hy : unit y) :
    cross (harm4 x) (harm4 y) = K₄ ((dot x y)^2) := by
  have hz : cross2 (tr (harm4 x)) (shifted y (1/14)) = 0 := by
    simp [cross2,tr_harm x hx]
  rw [cross_diff, cross_lift _ _ (sym_harm x), hz, cross_symm, cross_diff,
    cross_lift _ _ (sym_prod y), cross_symm (prod4 y) (prod4 x), cross_prod]
  have ht : tr (prod4 y) = (fun c d => y c * y d) := funext fun c => funext fun d => tr_prod y hy c d
  rw [ht,cross_shift _ _ hy]
  unfold K₄
  ring

def squares (x : Idx → Vec) (i j : Idx) := (dot (x i) (x j))^2

theorem psd_gram {κ : Type*} [Fintype κ] {x : Idx → Vec} {K : ℝ → ℝ}
    (g : Idx → κ → ℝ) (hg : ∀ i j, (∑ a, g i a * g j a) = K (squares x i j)) :
    PSD (squares x) K := by
  intro w
  have h : 0 ≤ ∑ a, (∑ i, w i * g i a)^2 := sum_nonneg fun _ _ => sq_nonneg _
  apply h.trans_eq
  calc
    _ = ∑ a, ∑ i, ∑ j, w i * g i a * (w j * g j a) := by simp only [sq,sum_mul_sum]
    _ = ∑ i, ∑ j, ∑ a, w i * g i a * (w j * g j a) := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← hg i j, mul_sum]
      exact sum_congr rfl fun a _ => by ring

theorem psd₂ (x : Idx → Vec) (hx : ∀ i, unit (x i)) : PSD (squares x) K₂ := by
  refine psd_gram (fun i (p : I × I) => shifted (x i) (1/5) p.1 p.2) ?_
  intro i j
  simp only [Fintype.sum_prod_type]
  exact gram_two (x i) (x j) (hx i) (hx j)

theorem psd₄ (x : Idx → Vec) (hx : ∀ i, unit (x i)) : PSD (squares x) K₄ := by
  refine psd_gram (fun i (p : I × I × I × I) => harm4 (x i) p.1 p.2.1 p.2.2.1 p.2.2.2) ?_
  intro i j
  simp only [Fintype.sum_prod_type]
  exact gram_four (x i) (x j) (hx i) (hx j)

lemma sym_squares (x : Idx → Vec) (i j : Idx) : squares x i j = squares x j i := by
  unfold squares dot
  rw [show (∑ a, x i a * x j a) = ∑ a, x j a * x i a from
    sum_congr rfl fun _ _ => mul_comm _ _]

lemma diag_squares (x : Idx → Vec) (hx : ∀ i, unit (x i)) (i : Idx) :
    squares x i i = 1 := by rw [squares,show dot (x i) (x i) = 1 from hx i,one_pow]

/-- The quantitative bound on any number of good rows in five real dimensions. -/
theorem row_bound_5 (x : Idx → Vec) (hx : ∀ i, unit (x i)) (G : Finset Idx)
    (hg : ∀ i ∈ G, ∀ j, i ≠ j → (dot (x i) (x j))^2 ≤ 1/4) :
    1296/1535 * (25 * (G.card : ℝ) / 1728 - 7/64) ≤ R (squares x) G :=
  moment_bound (fun i hi j h => ⟨sq_nonneg _, hg i hi j h⟩)
    (sym_squares x) (diag_squares x hx) (psd₂ x hx) (psd₄ x hx)

/-- No 21 unit vectors in five dimensions are pairwise absolutely compatible. -/
theorem no_twenty_one_5 (x : Idx → Vec) (hx : ∀ i, unit (x i))
    (hg : ∀ i j, i ≠ j → (dot (x i) (x j))^2 ≤ 1/4) : False :=
  no_twenty_one (sym_squares x) (diag_squares x hx) (psd₂ x hx) (psd₄ x hx)
    (fun i j h => ⟨sq_nonneg _, hg i j h⟩)

/-- Any exceptional pair among 21 unit vectors in five real dimensions has
squared inner product larger than 0.41739 if the other 19 rows are good. -/
theorem strong_edge_5 (x : Idx → Vec) {a b : Idx} (hab : a ≠ b) (hx : ∀ i, unit (x i))
    (hg : ∀ i, i ≠ a → i ≠ b → ∀ j, i ≠ j → (dot (x i) (x j))^2 ≤ 1/4) :
    41739/100000 < (dot (x a) (x b))^2 :=
  strong_edge hab (sym_squares x) (diag_squares x hx) (psd₂ x hx) (psd₄ x hx)
    (sq_nonneg _) (fun i ha hb j h => ⟨sq_nonneg _, hg i ha hb j h⟩)

/-- For a one-sided kissing code the exceptional dot product is below -0.646. -/
theorem strong_edge_signed_5 (x : Idx → Vec) {a b : Idx} (hab : a ≠ b)
    (hx : ∀ i, unit (x i)) (hupper : dot (x a) (x b) ≤ 1/2)
    (hg : ∀ i, i ≠ a → i ≠ b → ∀ j, i ≠ j → (dot (x i) (x j))^2 ≤ 1/4) :
    dot (x a) (x b) < -(646/1000) := by
  have h := strong_edge_5 x hab hx hg
  by_contra! hh
  nlinarith

end
end KissingRows
#print axioms KissingRows.row_bound_5
#print axioms KissingRows.no_twenty_one_5
#print axioms KissingRows.strong_edge_5
#print axioms KissingRows.strong_edge_signed_5
