import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2

-- Step ComplexityTheory.P_ne_NP.R1.H2.R2.H2: Cook-Reckhow proof system construction
-- Credit: @MatthewTomas

/-!
# Cook-Reckhow Proof System Construction (`ComplexityTheory.P_ne_NP.R1.H2.R2.H2`)

Given any polynomial-time `FinTM2` decider `M` for the 2-bit-stream CNF-SAT language of
`ComplexityTheory.P_ne_NP.R1.H2.R2`, constructs a subroutine-embedding `FinTM2` computing a sound,
polynomially bounded Cook-Reckhow propositional proof system for CNF-UNSAT in time
`M.time + 3 * X + 5`.
-/

namespace CookReckhowH2

open ComplexityTheory Computability Turing StateTransition

def evalCNF (x w : List Bool) : Bool :=
  (x.foldl (fun (st : Bool × Bool × ℕ × Option Bool) (b : Bool) =>
    match st.2.2.2 with
    | none => (st.1, st.2.1, st.2.2.1, some b)
    | some false =>
      if b then (st.1 && st.2.1, false, 0, none)
      else (st.1, st.2.1, st.2.2.1 + 1, none)
    | some true =>
      (st.1, st.2.1 || (w[st.2.2.1]?.getD false == b), st.2.2.1 + 1, none))
    (true, false, 0, none)).1

/-- Concrete unsatisfiable CNF formula `(x₀) ∧ (¬x₀)`. -/
def unsatFormula : List Bool :=
  [true, true, false, true, true, false, false, true]

lemma evalCNF_unsatFormula (w : List Bool) : evalCNF unsatFormula w = false := by
  cases w with
  | nil => rfl
  | cons b rest =>
    cases b <;> rfl

/-- Push a list of symbols onto stack `k`, then execute `q`. -/
def pushList {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | a :: as, q => TM2.Stmt.push k (fun _ => a) (pushList k as q)

lemma stepAux_pushList {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (l : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ i, List (Γ i)) :
    TM2.stepAux (pushList k l q) v S =
      TM2.stepAux q v (Function.update S k (l.reverse ++ S k)) := by
  induction l generalizing S with
  | nil =>
    simp [pushList, Function.update_eq_self]
  | cons a as ih =>
    simp only [pushList, TM2.stepAux]
    rw [ih]
    congr 1
    funext i
    by_cases hi : i = k
    · subst hi
      simp [Function.update, List.reverse_cons, List.append_assoc]
    · simp [Function.update, hi]

abbrev kInp : Fin 4 := 0
abbrev kTmp : Fin 4 := 1
abbrev kBak : Fin 4 := 2
abbrev kOut : Fin 4 := 3

abbrev lCopyToTmp : Fin 6 := 0
abbrev lMoveToM : Fin 6 := 1
abbrev lReadOut : Fin 6 := 2
abbrev lRestoreBak : Fin 6 := 3
abbrev lDrainBak : Fin 6 := 4
abbrev lWriteUnsat : Fin 6 := 5

abbrev PSΓ (tm : FinTM2) : tm.K ⊕ Fin 4 → Type
  | .inl k => tm.Γ k
  | .inr _ => Bool

def liftStmt {tm : FinTM2} :
    TM2.Stmt tm.Γ tm.Λ tm.σ →
    TM2.Stmt (PSΓ tm) (tm.Λ ⊕ Fin 6) (tm.σ × Option Bool)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftStmt q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftStmt q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftStmt q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr lReadOut)

def combStk {tm : FinTM2} (Sm : ∀ k : tm.K, List (tm.Γ k)) (Sp : Fin 4 → List Bool) :
    ∀ k : tm.K ⊕ Fin 4, List (PSΓ tm k)
  | .inl k => Sm k
  | .inr j => Sp j

lemma combStk_update_inl {tm : FinTM2} [DecidableEq tm.K] [DecidableEq (tm.K ⊕ Fin 4)]
    (Sm : ∀ k : tm.K, List (tm.Γ k)) (Sp : Fin 4 → List Bool)
    (k : tm.K) (v : List (tm.Γ k)) :
    Function.update (combStk Sm Sp) (.inl k) v = combStk (Function.update Sm k v) Sp := by
  funext x
  cases x with
  | inl k' =>
    by_cases h : k' = k
    · subst h; simp [Function.update, combStk]
    · simp [Function.update, combStk, h]
  | inr j =>
    simp [Function.update, combStk]

lemma combStk_update_inr {tm : FinTM2} [DecidableEq (tm.K ⊕ Fin 4)]
    (Sm : ∀ k : tm.K, List (tm.Γ k)) (Sp : Fin 4 → List Bool)
    (j : Fin 4) (v : List Bool) :
    Function.update (combStk Sm Sp) (.inr j) v = combStk Sm (Function.update Sp j v) := by
  funext x
  cases x with
  | inl k =>
    simp [Function.update, combStk]
  | inr j' =>
    by_cases h : j' = j
    · subst h; simp [Function.update, combStk]
    · simp [Function.update, combStk, h]

lemma stepAux_liftStmt {tm : FinTM2} [DecidableEq tm.K] [DecidableEq (tm.K ⊕ Fin 4)]
    (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (ob : Option Bool)
    (Sm : ∀ k : tm.K, List (tm.Γ k)) (Sp : Fin 4 → List Bool) :
    TM2.stepAux (liftStmt q) (v, ob) (combStk Sm Sp) =
      ⟨some (match (TM2.stepAux q v Sm).l with | some l' => .inl l' | none => .inr lReadOut),
       ((TM2.stepAux q v Sm).var, ob),
       combStk (TM2.stepAux q v Sm).stk Sp⟩ := by
  induction q generalizing v Sm with
  | push k f q ih =>
    dsimp only [liftStmt, TM2.stepAux, combStk]
    rw [combStk_update_inl]
    exact ih v (Function.update Sm k (f v :: Sm k))
  | peek k f q ih =>
    dsimp only [liftStmt, TM2.stepAux, combStk]
    exact ih (f v (Sm k).head?) Sm
  | pop k f q ih =>
    dsimp only [liftStmt, TM2.stepAux, combStk]
    rw [combStk_update_inl]
    exact ih (f v (Sm k).head?) (Function.update Sm k (Sm k).tail)
  | load f q ih =>
    dsimp only [liftStmt, TM2.stepAux]
    exact ih (f v) Sm
  | branch f q₁ q₂ ih₁ ih₂ =>
    dsimp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v Sm
    · exact ih₁ v Sm
  | goto f =>
    simp [liftStmt, TM2.stepAux]
  | halt =>
    simp [liftStmt, TM2.stepAux]

abbrev proofSysTM {L : List Bool → Bool}
    (M : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode L) :
    FinTM2 where
  K := M.tm.K ⊕ Fin 4
  kDecidableEq := @instDecidableEqSum M.tm.K (Fin 4) M.tm.kDecidableEq inferInstance
  kFin := @instFintypeSum M.tm.K (Fin 4) M.tm.kFin inferInstance
  k₀ := .inr kInp
  k₁ := .inr kOut
  Γ := PSΓ M.tm
  Λ := M.tm.Λ ⊕ Fin 6
  main := .inr lCopyToTmp
  ΛFin := @instFintypeSum M.tm.Λ (Fin 6) M.tm.ΛFin inferInstance
  σ := M.tm.σ × Option Bool
  initialState := (M.tm.initialState, none)
  σFin := @instFintypeProd M.tm.σ (Option Bool) M.tm.σFin inferInstance
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := fun l =>
    match l with
    | .inl l' => liftStmt (M.tm.m l')
    | .inr ⟨0, _⟩ =>
      .pop (.inr kInp) (fun s o => (s.1, o))
        (.branch (fun s => s.2.isSome)
          (.push (.inr kTmp) (fun s => s.2.getD false)
            (.push (.inr kBak) (fun s => s.2.getD false)
              (.load (fun s => (s.1, none)) (.goto (fun _ => .inr lCopyToTmp)))))
          (.goto (fun _ => .inr lMoveToM)))
    | .inr ⟨1, _⟩ =>
      .pop (.inr kTmp) (fun s o => (s.1, o))
        (.branch (fun s => s.2.isSome)
          (.push (.inl M.tm.k₀) (fun s => M.inputAlphabet.invFun (s.2.getD false))
            (.load (fun s => (s.1, none)) (.goto (fun _ => .inr lMoveToM))))
          (.goto (fun _ => .inl M.tm.main)))
    | .inr ⟨2, _⟩ =>
      .pop (.inl M.tm.k₁) (fun s o => (s.1, o.map M.outputAlphabet))
        (.branch (fun s => s.2.getD false)
          (.load (fun s => (s.1, none)) (.goto (fun _ => .inr lDrainBak)))
          (.load (fun s => (s.1, none)) (.goto (fun _ => .inr lRestoreBak))))
    | .inr ⟨3, _⟩ =>
      .pop (.inr kBak) (fun s o => (s.1, o))
        (.branch (fun s => s.2.isSome)
          (.push (.inr kOut) (fun s => s.2.getD false)
            (.load (fun s => (s.1, none)) (.goto (fun _ => .inr lRestoreBak))))
          .halt)
    | .inr ⟨4, _⟩ =>
      .pop (.inr kBak) (fun s o => (s.1, o))
        (.branch (fun s => s.2.isSome)
          (.load (fun s => (s.1, none)) (.goto (fun _ => .inr lDrainBak)))
          (.goto (fun _ => .inr lWriteUnsat)))
    | .inr ⟨5, _⟩ =>
      pushList (.inr kOut) (BitstringEncoding.bitEncode unsatFormula).reverse .halt

def mkSp (inp tmp bak out : List Bool) : Fin 4 → List Bool
  | ⟨0, _⟩ => inp
  | ⟨1, _⟩ => tmp
  | ⟨2, _⟩ => bak
  | ⟨3, _⟩ => out

def emptySm (tm : FinTM2) : ∀ k : tm.K, List (tm.Γ k) := fun _ => []

def evals_one {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_rfl⟩

def evals_cast {α : Type*} {f : α → Option α} {a b₁ b₂ : α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a (some b₁) m₁) (hb : b₁ = b₂) (hm : m₁ ≤ m₂) :
    EvalsToInTime f a (some b₂) m₂ :=
  ⟨⟨h.steps, by rw [← hb]; exact h.evals_in_steps⟩, le_trans h.steps_le_m hm⟩

lemma mkSp_update_0 (inp tmp bak out v : List Bool) :
    Function.update (mkSp inp tmp bak out) kInp v = mkSp v tmp bak out := by
  funext i; fin_cases i <;> rfl

lemma mkSp_update_1 (inp tmp bak out v : List Bool) :
    Function.update (mkSp inp tmp bak out) kTmp v = mkSp inp v bak out := by
  funext i; fin_cases i <;> rfl

lemma mkSp_update_2 (inp tmp bak out v : List Bool) :
    Function.update (mkSp inp tmp bak out) kBak v = mkSp inp tmp v out := by
  funext i; fin_cases i <;> rfl

lemma mkSp_update_3 (inp tmp bak out v : List Bool) :
    Function.update (mkSp inp tmp bak out) kOut v = mkSp inp tmp bak v := by
  funext i; fin_cases i <;> rfl

lemma proofSysTM_step_some {L : List Bool → Bool}
    (M : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode L)
    (l : M.tm.Λ ⊕ Fin 6) (v : M.tm.σ × Option Bool)
    (S : ∀ k : M.tm.K ⊕ Fin 4, List (PSΓ M.tm k)) :
    (proofSysTM M).step ⟨some l, v, S⟩ =
      some (@TM2.stepAux (M.tm.K ⊕ Fin 4) (PSΓ M.tm)
        (M.tm.Λ ⊕ Fin 6) (M.tm.σ × Option Bool)
        (@instDecidableEqSum M.tm.K (Fin 4) M.tm.kDecidableEq inferInstance)
        ((proofSysTM M).m l) v S) :=
  rfl

def evals_copyToTmp {L : List Bool → Bool}
    (M : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode L)
    (s tmp bak : List Bool) :
    EvalsToInTime (proofSysTM M).step
      ⟨some (.inr lCopyToTmp), (M.tm.initialState, none),
        combStk (emptySm M.tm) (mkSp s tmp bak [])⟩
      (some ⟨some (.inr lMoveToM), (M.tm.initialState, none),
        combStk (emptySm M.tm) (mkSp [] (s.reverse ++ tmp) (s.reverse ++ bak) [])⟩)
      (s.length + 1) := by
  letI : DecidableEq M.tm.K := M.tm.kDecidableEq
  induction s generalizing tmp bak with
  | nil =>
    apply evals_one
    rw [proofSysTM_step_some]
    dsimp only [proofSysTM, lCopyToTmp, TM2.stepAux, combStk, mkSp]
    rw [combStk_update_inr, mkSp_update_0]
    rfl
  | cons b bs ih =>
    have hstep :
        (proofSysTM M).step
          ⟨some (.inr lCopyToTmp), (M.tm.initialState, none),
            combStk (emptySm M.tm) (mkSp (b :: bs) tmp bak [])⟩ =
        some ⟨some (.inr lCopyToTmp), (M.tm.initialState, none),
          combStk (emptySm M.tm) (mkSp bs (b :: tmp) (b :: bak) [])⟩ := by
      rw [proofSysTM_step_some]
      dsimp only [proofSysTM, lCopyToTmp, TM2.stepAux, combStk, mkSp]
      rw [combStk_update_inr, mkSp_update_0, combStk_update_inr, mkSp_update_1,
        combStk_update_inr, mkSp_update_2]
      rfl
    have h2 := ih (b :: tmp) (b :: bak)
    have htr := EvalsToInTime.trans _ 1 (bs.length + 1) _ _ _ (evals_one hstep) h2
    exact evals_cast htr
      (by simp only [List.reverse_cons, List.append_assoc]; rfl)
      (by simp only [List.length_cons]; omega)

def evals_moveToM {L : List Bool → Bool}
    (M : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode L)
    (tmp bak : List Bool) (acc : List (M.tm.Γ M.tm.k₀)) :
    let Sm (u : List (M.tm.Γ M.tm.k₀)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
      @Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq (emptySm M.tm) M.tm.k₀ u
    EvalsToInTime (proofSysTM M).step
      ⟨some (.inr lMoveToM), (M.tm.initialState, none),
        combStk (Sm acc) (mkSp [] tmp bak [])⟩
      (some ⟨some (.inl M.tm.main), (M.tm.initialState, none),
        combStk (Sm ((tmp.reverse.map M.inputAlphabet.invFun) ++ acc)) (mkSp [] [] bak [])⟩)
      (tmp.length + 1) := by
  letI : DecidableEq M.tm.K := M.tm.kDecidableEq
  induction tmp generalizing acc with
  | nil =>
    apply evals_one
    rw [proofSysTM_step_some]
    dsimp only [proofSysTM, lMoveToM, TM2.stepAux, combStk, mkSp]
    rw [combStk_update_inr, mkSp_update_1]
    rfl
  | cons b bs ih =>
    have hstep :
        (proofSysTM M).step
          ⟨some (.inr lMoveToM), (M.tm.initialState, none),
            combStk (Function.update (emptySm M.tm) M.tm.k₀ acc) (mkSp [] (b :: bs) bak [])⟩ =
        some ⟨some (.inr lMoveToM), (M.tm.initialState, none),
          combStk (Function.update (emptySm M.tm) M.tm.k₀ (M.inputAlphabet.invFun b :: acc))
            (mkSp [] bs bak [])⟩ := by
      rw [proofSysTM_step_some]
      dsimp only [proofSysTM, lMoveToM, TM2.stepAux, combStk, mkSp]
      rw [combStk_update_inr, mkSp_update_1, combStk_update_inl]
      dsimp only [combStk]
      rw [Function.update_self, Function.update_idem]
      rfl
    have h2 := ih (M.inputAlphabet.invFun b :: acc)
    have htr := EvalsToInTime.trans _ 1 (bs.length + 1) _ _ _ (evals_one hstep) h2
    exact evals_cast htr
      (by simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc]; rfl)
      (by simp only [List.length_cons]; omega)

lemma evals_sim_M {L : List Bool → Bool}
    (M : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode L)
    (n : ℕ) (c₀ c₁ : M.tm.Cfg) (Sp : Fin 4 → List Bool)
    (hl₀ : c₀.l.isSome = true) (hl₁ : c₁.l = none)
    (heval : (flip Option.bind M.tm.step)^[n] (some c₀) = some c₁) :
    (flip Option.bind (proofSysTM M).step)^[n]
      (some ⟨c₀.l.map Sum.inl, (c₀.var, none), combStk c₀.stk Sp⟩) =
    some ⟨some (.inr lReadOut), (c₁.var, none), combStk c₁.stk Sp⟩ := by
  let _ : DecidableEq M.tm.K := M.tm.kDecidableEq
  induction n generalizing c₀ with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval
    subst heval
    simp [hl₁] at hl₀
  | succ k ih =>
    rw [Function.iterate_succ_apply] at heval ⊢
    rcases c₀ with ⟨cl, cvar, cstk⟩
    cases cl with
    | none => simp at hl₀
    | some l₀ =>
      set cmid : M.tm.Cfg := @TM2.stepAux M.tm.K M.tm.Γ M.tm.Λ M.tm.σ M.tm.kDecidableEq
        (M.tm.m l₀) cvar cstk
      have hstepM : M.tm.step ⟨some l₀, cvar, cstk⟩ = some cmid := rfl
      change (flip Option.bind M.tm.step)^[k] (M.tm.step ⟨some l₀, cvar, cstk⟩) = some c₁ at heval
      rw [hstepM] at heval
      have hstepP :
          (proofSysTM M).step ⟨some (.inl l₀), (cvar, none), combStk cstk Sp⟩ =
          some (⟨some (match cmid.l with | some l' => .inl l' | none => .inr lReadOut),
                (cmid.var, none), combStk cmid.stk Sp⟩ : (proofSysTM M).Cfg) := by
        rw [proofSysTM_step_some]
        dsimp only [proofSysTM]
        have h := @stepAux_liftStmt M.tm M.tm.kDecidableEq
          (@instDecidableEqSum M.tm.K (Fin 4) M.tm.kDecidableEq inferInstance)
          (M.tm.m l₀) cvar none cstk Sp
        rw [h]
        dsimp only [cmid]
        congr 1
        congr 1
        cases (@TM2.stepAux M.tm.K M.tm.Γ M.tm.Λ M.tm.σ M.tm.kDecidableEq (M.tm.m l₀) cvar cstk).l <;>
          rfl
      change (flip Option.bind (proofSysTM M).step)^[k]
        ((proofSysTM M).step ⟨some (.inl l₀), (cvar, none), combStk cstk Sp⟩) = _
      rw [hstepP]
      cases hmid : cmid.l with
      | none =>
        cases k with
        | zero =>
          simp only [Function.iterate_zero_apply, Option.some.injEq] at heval
          subst heval
          rfl
        | succ k' =>
          rw [Function.iterate_succ_apply] at heval
          have hnone : M.tm.step cmid = none := by
            have : ∀ c : M.tm.Cfg, c.l = none → M.tm.step c = none := by
              rintro ⟨l, v, s⟩ hl
              cases hl
              rfl
            exact this cmid hmid
          change (flip Option.bind M.tm.step)^[k'] (M.tm.step cmid) = some c₁ at heval
          rw [hnone] at heval
          have hbot : ∀ m, (flip Option.bind M.tm.step)^[m] none = none := by
            intro m
            induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
          rw [hbot k'] at heval
          cases heval
      | some lmid =>
        have hih := ih cmid (by simp [hmid]) heval
        rw [hmid] at hih
        exact hih

def evals_restoreBak {L : List Bool → Bool}
    (M : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode L)
    (bak out : List Bool) :
    EvalsToInTime (proofSysTM M).step
      ⟨some (.inr lRestoreBak), (M.tm.initialState, none),
        combStk (emptySm M.tm) (mkSp [] [] bak out)⟩
      (some ⟨none, (M.tm.initialState, none),
        combStk (emptySm M.tm) (mkSp [] [] [] (bak.reverse ++ out))⟩)
      (bak.length + 1) := by
  letI : DecidableEq M.tm.K := M.tm.kDecidableEq
  induction bak generalizing out with
  | nil =>
    apply evals_one
    rw [proofSysTM_step_some]
    dsimp only [proofSysTM, lRestoreBak, TM2.stepAux, combStk, mkSp]
    rw [combStk_update_inr, mkSp_update_2]
    rfl
  | cons b bs ih =>
    have hstep :
        (proofSysTM M).step
          ⟨some (.inr lRestoreBak), (M.tm.initialState, none),
            combStk (emptySm M.tm) (mkSp [] [] (b :: bs) out)⟩ =
        some ⟨some (.inr lRestoreBak), (M.tm.initialState, none),
          combStk (emptySm M.tm) (mkSp [] [] bs (b :: out))⟩ := by
      rw [proofSysTM_step_some]
      dsimp only [proofSysTM, lRestoreBak, TM2.stepAux, combStk, mkSp]
      rw [combStk_update_inr, mkSp_update_2, combStk_update_inr, mkSp_update_3]
      rfl
    have h2 := ih (b :: out)
    have htr := EvalsToInTime.trans _ 1 (bs.length + 1) _ _ _ (evals_one hstep) h2
    exact evals_cast htr
      (by simp only [List.reverse_cons, List.append_assoc]; rfl)
      (by simp only [List.length_cons]; omega)

def evals_drainBak {L : List Bool → Bool}
    (M : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode L)
    (bak : List Bool) :
    EvalsToInTime (proofSysTM M).step
      ⟨some (.inr lDrainBak), (M.tm.initialState, none),
        combStk (emptySm M.tm) (mkSp [] [] bak [])⟩
      (some ⟨some (.inr lWriteUnsat), (M.tm.initialState, none),
        combStk (emptySm M.tm) (mkSp [] [] [] [])⟩)
      (bak.length + 1) := by
  letI : DecidableEq M.tm.K := M.tm.kDecidableEq
  induction bak with
  | nil =>
    apply evals_one
    rw [proofSysTM_step_some]
    dsimp only [proofSysTM, lDrainBak, TM2.stepAux, combStk, mkSp]
    rw [combStk_update_inr, mkSp_update_2]
    rfl
  | cons b bs ih =>
    have hstep :
        (proofSysTM M).step
          ⟨some (.inr lDrainBak), (M.tm.initialState, none),
            combStk (emptySm M.tm) (mkSp [] [] (b :: bs) [])⟩ =
        some ⟨some (.inr lDrainBak), (M.tm.initialState, none),
          combStk (emptySm M.tm) (mkSp [] [] bs [])⟩ := by
      rw [proofSysTM_step_some]
      dsimp only [proofSysTM, lDrainBak, TM2.stepAux, combStk, mkSp]
      rw [combStk_update_inr, mkSp_update_2]
      rfl
    have htr := EvalsToInTime.trans _ 1 (bs.length + 1) _ _ _ (evals_one hstep) ih
    exact evals_cast htr rfl (by simp only [List.length_cons]; omega)

def evals_writeUnsat {L : List Bool → Bool}
    (M : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode L) :
    EvalsToInTime (proofSysTM M).step
      ⟨some (.inr lWriteUnsat), (M.tm.initialState, none),
        combStk (emptySm M.tm) (mkSp [] [] [] [])⟩
      (some ⟨none, (M.tm.initialState, none),
        combStk (emptySm M.tm) (mkSp [] [] [] (BitstringEncoding.bitEncode unsatFormula))⟩)
      1 := by
  letI : DecidableEq M.tm.K := M.tm.kDecidableEq
  apply evals_one
  rw [proofSysTM_step_some]
  dsimp only [proofSysTM, lWriteUnsat]
  rw [stepAux_pushList]
  dsimp only [TM2.stepAux, combStk, mkSp]
  rw [combStk_update_inr, mkSp_update_3]
  simp only [List.reverse_reverse, List.append_nil]
  rfl

lemma initList_eq {L : List Bool → Bool}
    (M : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode L)
    (s : List Bool) :
    initList (proofSysTM M) s =
      ⟨some (.inr lCopyToTmp), (M.tm.initialState, none),
        combStk (emptySm M.tm) (mkSp s [] [] [])⟩ := by
  unfold initList
  congr 1
  funext k
  cases k with
  | inl k' => simp [proofSysTM, combStk, emptySm]
  | inr j =>
    fin_cases j
    · rfl
    · simp [proofSysTM, combStk, mkSp, kInp]
    · simp [proofSysTM, combStk, mkSp, kInp]
    · simp [proofSysTM, combStk, mkSp, kInp]

lemma haltList_eq {L : List Bool → Bool}
    (M : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode L)
    (s : List Bool) :
    haltList (proofSysTM M) s =
      ⟨none, (M.tm.initialState, none),
        combStk (emptySm M.tm) (mkSp [] [] [] s)⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k with
  | inl k' => simp [proofSysTM, combStk, emptySm]
  | inr j =>
    fin_cases j
    · simp [proofSysTM, combStk, mkSp, kOut]
    · simp [proofSysTM, combStk, mkSp, kOut]
    · simp [proofSysTM, combStk, mkSp, kOut]
    · rfl

lemma initList_M_stk {L : List Bool → Bool}
    (M : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode L)
    (s : List (M.tm.Γ M.tm.k₀)) :
    (initList M.tm s).stk =
      @Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq (emptySm M.tm) M.tm.k₀ s := by
  let _ : DecidableEq M.tm.K := M.tm.kDecidableEq
  funext k
  by_cases h : k = M.tm.k₀
  · subst h; simp [initList, Function.update]
  · simp [initList, emptySm, Function.update, h]

lemma update_emptySm_nil {tm : FinTM2} (k : tm.K) :
    @Function.update tm.K (fun i => List (tm.Γ i)) tm.kDecidableEq (emptySm tm) k [] =
      emptySm tm := by
  funext i
  by_cases h : i = k
  · subst h; simp [Function.update, emptySm]
  · simp [Function.update, emptySm, h]

lemma haltList_M_pop {L : List Bool → Bool}
    (M : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode L)
    (b : Bool) :
    let hstk := (haltList M.tm [M.outputAlphabet.invFun b]).stk
    hstk M.tm.k₁ = [M.outputAlphabet.invFun b] ∧
    @Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq hstk M.tm.k₁ [] =
      emptySm M.tm := by
  constructor
  · simp [haltList]
  · funext k
    by_cases h : k = M.tm.k₁
    · subst h; simp [Function.update, emptySm]
    · simp [haltList, Function.update, emptySm, h]

theorem proofSys_isPolyTime {L : List Bool → Bool}
    (M : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode L) :
    IsPolyTime (fun π : List Bool => if L π then unsatFormula else π) := by
  refine ⟨{
    tm := proofSysTM M
    inputAlphabet := Equiv.cast rfl
    outputAlphabet := Equiv.cast rfl
    time := M.time + Polynomial.C 3 * Polynomial.X + Polynomial.C 5
    outputsFun := fun π => by
      letI : DecidableEq M.tm.K := M.tm.kDecidableEq
      set s := BitstringEncoding.bitEncode π
      have hcopy := evals_copyToTmp M s [] []
      simp only [List.append_nil] at hcopy
      have hmove := evals_moveToM M s.reverse s.reverse []
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hmove
      rw [update_emptySm_nil M.tm.k₀, ← initList_M_stk M (s.map M.inputAlphabet.invFun)] at hmove
      have hM := M.outputsFun π
      have hM_sim :
          EvalsToInTime (proofSysTM M).step
            ⟨some (.inl M.tm.main), (M.tm.initialState, none),
              combStk (initList M.tm (s.map M.inputAlphabet.invFun)).stk
                (mkSp [] [] s.reverse [])⟩
            (some ⟨some (.inr lReadOut), (M.tm.initialState, none),
              combStk (haltList M.tm [M.outputAlphabet.invFun (L π)]).stk
                (mkSp [] [] s.reverse [])⟩)
            (M.time.eval s.length) := by
        refine ⟨⟨hM.steps, ?_⟩, hM.steps_le_m⟩
        have hsim := evals_sim_M M hM.steps
          (initList M.tm (s.map M.inputAlphabet.invFun))
          (haltList M.tm [M.outputAlphabet.invFun (L π)])
          (mkSp [] [] s.reverse [])
          (by simp [initList]) (by simp [haltList])
        have hbout : BitstringEncoding.bitEncode (L π) = [L π] := rfl
        have hev : (flip Option.bind M.tm.step)^[hM.steps]
            (some (initList M.tm (s.map M.inputAlphabet.invFun))) =
            some (haltList M.tm [M.outputAlphabet.invFun (L π)]) := by
          simpa [s, hbout] using hM.evals_in_steps
        exact hsim hev
      have h12 := EvalsToInTime.trans _ _ _ _ _ _ hcopy hmove
      have h123 := EvalsToInTime.trans _ _ _ _ _ _ h12 hM_sim
      obtain ⟨hhead, htail⟩ := haltList_M_pop M (L π)
      have hread :
          (proofSysTM M).step
            ⟨some (.inr lReadOut), (M.tm.initialState, none),
              combStk (haltList M.tm [M.outputAlphabet.invFun (L π)]).stk
                (mkSp [] [] s.reverse [])⟩ =
          some ⟨some (.inr (if L π then lDrainBak else lRestoreBak)),
            (M.tm.initialState, none),
            combStk (emptySm M.tm) (mkSp [] [] s.reverse [])⟩ := by
        rw [proofSysTM_step_some]
        dsimp only [proofSysTM, lReadOut, TM2.stepAux, combStk]
        rw [hhead]
        simp only [List.head?_cons, Option.map_some, Option.getD_some, List.tail_cons]
        have hrinv : M.outputAlphabet (M.outputAlphabet.invFun (L π)) = L π :=
          M.outputAlphabet.right_inv (L π)
        rw [hrinv, combStk_update_inl, htail]
        cases L π <;> rfl
      have h1234 := EvalsToInTime.trans _ _ _ _ _ _ h123 (evals_one hread)
      have hpoly : (M.time + Polynomial.C 3 * Polynomial.X + Polynomial.C 5).eval s.length =
          M.time.eval s.length + 3 * s.length + 5 := by
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      change EvalsToInTime (proofSysTM M).step
        (initList (proofSysTM M) (List.map id s))
        (some (haltList (proofSysTM M)
          (List.map id (BitstringEncoding.bitEncode (if L π then unsatFormula else π)))))
        ((M.time + Polynomial.C 3 * Polynomial.X + Polynomial.C 5).eval s.length)
      rw [List.map_id, List.map_id, initList_eq M s]
      cases hL : L π
      · simp only [hL, Bool.false_eq_true, ↓reduceIte] at h1234 ⊢
        have hrest := evals_restoreBak M s.reverse []
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hrest
        have hfin := EvalsToInTime.trans _ _ _ _ _ _ h1234 hrest
        exact evals_cast hfin (haltList_eq M s).symm (by rw [hpoly]; omega)
      · simp only [hL, ↓reduceIte] at h1234 ⊢
        have hdrain := evals_drainBak M s.reverse
        simp only [List.length_reverse] at hdrain
        have hwrite := evals_writeUnsat M
        have hfin1 := EvalsToInTime.trans _ _ _ _ _ _ h1234 hdrain
        have hfin := EvalsToInTime.trans _ _ _ _ _ _ hfin1 hwrite
        exact evals_cast hfin
          (haltList_eq M (BitstringEncoding.bitEncode unsatFormula)).symm (by rw [hpoly]; omega)
  }⟩

end CookReckhowH2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2.H2 := by
  intro hSatP
  let L : List Bool → Bool := fun x =>
    @decide (∃ w : List Bool, w.length = x.length + 1 ∧ CookReckhowH2.evalCNF x w = true)
      (Classical.propDecidable _)
  have hLspec : ∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length = x.length + 1 ∧ CookReckhowH2.evalCNF x w = true := by
    intro x
    simp [L]
  obtain ⟨M⟩ := hSatP L (fun x => hLspec x)
  refine ⟨fun π => if L π then CookReckhowH2.unsatFormula else π, Polynomial.X,
    CookReckhowH2.proofSys_isPolyTime M, ?_, ?_⟩
  · intro π w hw
    by_cases hLπ : L π = true
    · simp only [hLπ, ↓reduceIte]
      exact CookReckhowH2.evalCNF_unsatFormula w
    · have hLf : L π = false := Bool.eq_false_iff.mpr hLπ
      simp only [hLf, Bool.false_eq_true, ↓reduceIte] at hw ⊢
      change CookReckhowH2.evalCNF π w = false
      by_contra hne
      have ht : CookReckhowH2.evalCNF π w = true := Bool.eq_true_of_not_eq_false hne
      have htrue : L π = true := (hLspec π).mpr ⟨w, hw, ht⟩
      exact hLπ htrue
  · intro φ hUnsat
    refine ⟨φ, by simp, ?_⟩
    have hLf : L φ = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      obtain ⟨w, hw, hev⟩ := (hLspec φ).mp ht
      have hf : CookReckhowH2.evalCNF φ w = false := hUnsat w hw
      rw [hev] at hf
      cases hf
    simp [hLf]
