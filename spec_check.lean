import SpohnArch
import WielandtEquality
import WielandtProperSCC
import WielandtClassification

/-!
Canonical theorem-statement invariance and kernel axiom-audit harness.
Compiled by verify.sh against the four .olean artifacts.
-/

namespace SpecCheck

-- 1. SpohnArch (9 flagship theorems)
example : ∀ {R : Type} [SpohnArch.NonnegOrderedMonoid R] {n : Nat}
    (T : Fin n → Fin n → SpohnArch.TVal R),
    SpohnArch.GlobalFiniteConv T →
    SpohnArch.SingleCriticalSCC T ∧ SpohnArch.CriticalAperiodic T ∧
      SpohnArch.NoUnreachableFiniteCycle T :=
  @SpohnArch.global_finite_conv_necessary

example : ∀ {R : Type} [SpohnArch.NonnegArch R] {n : Nat} (hn : 0 < n)
    (T : Fin n → Fin n → SpohnArch.TVal R) (hK : SpohnArch.IsSpohnKernel T),
    SpohnArch.SingleCriticalSCC T →
    SpohnArch.CriticalAperiodic T →
    SpohnArch.NoUnreachableFiniteCycle T →
    SpohnArch.GlobalFiniteConv T :=
  @SpohnArch.global_finite_conv_sufficient_arch

example : ∀ {R : Type} [SpohnArch.NonnegArch R] {n : Nat} (hn : 0 < n)
    (T : Fin n → Fin n → SpohnArch.TVal R) (hK : SpohnArch.IsSpohnKernel T),
    SpohnArch.GlobalFiniteConv T ↔
      SpohnArch.SingleCriticalSCC T ∧ SpohnArch.CriticalAperiodic T ∧
        SpohnArch.NoUnreachableFiniteCycle T :=
  @SpohnArch.global_finite_conv_iff_arch

example : ∀ {R : Type} [SpohnArch.NonnegOrderedMonoid R] {n : Nat}
    (T : Fin n → Fin n → SpohnArch.TVal R),
    SpohnArch.GlobalFiniteConv T ↔ SpohnArch.GlobalFiniteConvUniform T :=
  @SpohnArch.global_finite_conv_iff_uniform

example : ∀ {n : Nat} (hn : 0 < n)
    (T : Fin n → Fin n → SpohnArch.TVal Nat) (hK : SpohnArch.IsSpohnKernel T),
    SpohnArch.GlobalFiniteConv T ↔
      SpohnArch.SingleCriticalSCC T ∧ SpohnArch.CriticalAperiodic T ∧
        SpohnArch.NoUnreachableFiniteCycle T :=
  @SpohnArch.global_finite_conv_iff_nat

example : ∀ {n : Nat} (hn : 0 < n)
    (T : Fin n → Fin n → SpohnArch.TVal SpohnArch.QNonneg)
    (hK : SpohnArch.IsSpohnKernel T),
    SpohnArch.GlobalFiniteConv T ↔
      SpohnArch.SingleCriticalSCC T ∧ SpohnArch.CriticalAperiodic T ∧
        SpohnArch.NoUnreachableFiniteCycle T :=
  @SpohnArch.global_finite_conv_iff_qnonneg

example : ¬ (∀ ε M : SpohnArch.LexNat, ε ≠ SpohnArch.lexZero →
    ∃ k : Nat, SpohnArch.lexLe M (SpohnArch.nsmulR k ε)) :=
  @SpohnArch.lexNat_not_arch

example : SpohnArch.SingleCriticalSCC SpohnArch.T_nonarch ∧
    SpohnArch.CriticalAperiodic SpohnArch.T_nonarch ∧
    SpohnArch.NoUnreachableFiniteCycle SpohnArch.T_nonarch :=
  @SpohnArch.T_nonarch_three_conds

example : ¬ SpohnArch.GlobalFiniteConv SpohnArch.T_nonarch :=
  @SpohnArch.T_nonarch_not_global_conv

-- 2. WielandtEquality (4 flagship theorems)
example : ∀ {n g : Nat} {A : Fin n → Fin n → Bool},
    WielandtEquality.IsPrimitive A → WielandtEquality.HasSimpleCycle A g →
    ∀ u v t, (n - g) + (n - 1) * g ≤ t → WielandtEquality.BoolWalk A u v t :=
  @WielandtEquality.wielandt_primitive_upper

example : ∀ {n : Nat} (hn : 2 ≤ n),
    ¬ WielandtEquality.BoolWalk (WielandtEquality.W_bool n)
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
        ((n - 1) * (n - 1)) :=
  @WielandtEquality.W_bool_no_walk_sq

example : ∀ {n : Nat} (hn : 2 ≤ n) (u v : Fin n),
    ¬ (u.val = 0 ∧ v.val = 0) →
    WielandtEquality.BoolWalk (WielandtEquality.W_bool n) u v ((n - 1) * (n - 1)) :=
  @WielandtEquality.W_bool_walk_sq_of_ne_0_0

example : ∀ {n : Nat} (hn : 3 ≤ n) (A : Fin n → Fin n → Bool),
    WielandtEquality.IsPrimitive A →
    (∃ u0 v0 : Fin n, ¬ WielandtEquality.BoolWalk A u0 v0 ((n - 1) * (n - 1))) →
    ∃ σ : Fin n → Fin n,
      (∀ i j, σ i = σ j → i = j) ∧
      (∀ y, ∃ x, σ x = y) ∧
      (∀ i j, A (σ i) (σ j) = WielandtEquality.W_bool n i j) :=
  @WielandtEquality.wielandt_equality_iso

-- 3. WielandtProperSCC (6 flagship theorems)
example : ∀ {n r : Nat} {T : Fin n → Fin n → WielandtProperSCC.Trop} {C : Fin n → Prop}
    (idx : Fin n → Fin r),
    (∀ x y, ¬ C x → ¬ C y → idx x = idx y → x = y) →
    (∀ x lc, 1 ≤ lc → ¬ WielandtProperSCC.AvoidsWalk T C x x lc 0) →
    ∀ (W : Nat) {u v : Fin n} {L : Nat},
      WielandtProperSCC.AvoidsWalk T C u v L W → L + 1 ≤ r * (W + 1) :=
  @WielandtProperSCC.avoids_C_walk_weight_ge

example : ∀ (n k : Nat), 3 ≤ n → 1 ≤ k → k ≤ n - 1 →
    (if k = 1 then 2 * (n - 1) else (k - 1) * (k - 1) + 1 + 2 * (n - k)) ≤ (n - 1) * (n - 1) :=
  @WielandtProperSCC.proper_scc_upper_arith

example : ∀ {n k : Nat} {T : Fin n → Fin n → WielandtProperSCC.Trop} {C : Fin n → Prop}
    (_hn : 3 ≤ n) (_hk1 : 1 ≤ k) (_hkn : k ≤ n - 1)
    (idx : Fin n → Fin (n - k)),
    (∀ x y, ¬ C x → ¬ C y → idx x = idx y → x = y) →
    (∀ x lc, 1 ≤ lc → ¬ WielandtProperSCC.AvoidsWalk T C x x lc 0) →
    ∀ (hReach : Fin n → WielandtProperSCC.Trop),
    (∀ c v l w, C c → WielandtProperSCC.FinWalk T c v l w →
      match hReach v with | none => False | some D => D ≤ w) →
    (∀ v D, hReach v = some D → D ≤ n - k) →
    (∀ v x lc wc l2 w2, hReach v = none → 1 ≤ lc →
      WielandtProperSCC.AvoidsWalk T C x x lc wc → WielandtProperSCC.FinWalk T x v l2 w2 → False) →
    (∀ u v D, hReach v = some D → WielandtProperSCC.FinWalk T u v ((n - 1) * (n - 1)) D) →
    (∀ u v D, hReach v = some D →
      WielandtProperSCC.FinWalk T u v ((n - 1) * (n - 1)) D ∧
      ∀ W, WielandtProperSCC.FinWalk T u v ((n - 1) * (n - 1)) W → D ≤ W) ∧
    (∀ u v, hReach v = none → ∀ W, ¬ WielandtProperSCC.FinWalk T u v ((n - 1) * (n - 1)) W) :=
  @WielandtProperSCC.proper_scc_converged_at_sq

example : WielandtProperSCC.W2_a1 ≠ WielandtProperSCC.W2_aInf ∧ WielandtProperSCC.W2_a1 ≠ WielandtProperSCC.W2_b1 ∧
    WielandtProperSCC.W2_a1 ≠ WielandtProperSCC.W2_bInf ∧ WielandtProperSCC.W2_a1 ≠ WielandtProperSCC.Ext2_C1_a ∧
    WielandtProperSCC.W2_a1 ≠ WielandtProperSCC.Ext2_C1_b ∧ WielandtProperSCC.W2_aInf ≠ WielandtProperSCC.W2_b1 ∧
    WielandtProperSCC.W2_aInf ≠ WielandtProperSCC.W2_bInf ∧ WielandtProperSCC.W2_aInf ≠ WielandtProperSCC.Ext2_C1_a ∧
    WielandtProperSCC.W2_aInf ≠ WielandtProperSCC.Ext2_C1_b ∧ WielandtProperSCC.W2_b1 ≠ WielandtProperSCC.W2_bInf ∧
    WielandtProperSCC.W2_b1 ≠ WielandtProperSCC.Ext2_C1_a ∧ WielandtProperSCC.W2_b1 ≠ WielandtProperSCC.Ext2_C1_b ∧
    WielandtProperSCC.W2_bInf ≠ WielandtProperSCC.Ext2_C1_a ∧ WielandtProperSCC.W2_bInf ≠ WielandtProperSCC.Ext2_C1_b ∧
    WielandtProperSCC.Ext2_C1_a ≠ WielandtProperSCC.Ext2_C1_b :=
  @WielandtProperSCC.six_ext2_distinct

example : WielandtProperSCC.stepVec2 WielandtProperSCC.Ext2_C1_a WielandtProperSCC.init_C1_a ≠ WielandtProperSCC.kstar_C1_a :=
  @WielandtProperSCC.Ext2_C1_not_conv_1

example : ∀ (v : Fin 2 → WielandtProperSCC.Trop),
    (v ⟨0, by decide⟩ = some 0 ∨ v ⟨1, by decide⟩ = some 0) →
    WielandtProperSCC.stepVec2 WielandtProperSCC.Ext2_C1_a (WielandtProperSCC.stepVec2 WielandtProperSCC.Ext2_C1_a v) =
      WielandtProperSCC.kstar_C1_a :=
  @WielandtProperSCC.Ext2_C1_conv_2

-- 4. WielandtClassification (1 flagship summary theorem)
example :
    (∀ {n g : Nat} {A : Fin n → Fin n → Bool},
      WielandtEquality.IsPrimitive A → WielandtEquality.HasSimpleCycle A g →
      ∀ u v t, (n - g) + (n - 1) * g ≤ t → WielandtEquality.BoolWalk A u v t) ∧
    (∀ {n : Nat} (hn : 2 ≤ n),
      ¬ WielandtEquality.BoolWalk (WielandtEquality.W_bool n)
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
          ((n - 1) * (n - 1)) ∧
      ∀ u v : Fin n, ¬ (u.val = 0 ∧ v.val = 0) →
        WielandtEquality.BoolWalk (WielandtEquality.W_bool n) u v ((n - 1) * (n - 1))) ∧
    (∀ {n : Nat} (hn : 3 ≤ n) (A : Fin n → Fin n → Bool),
      WielandtEquality.IsPrimitive A →
      (∃ u0 v0 : Fin n, ¬ WielandtEquality.BoolWalk A u0 v0 ((n - 1) * (n - 1))) →
      ∃ σ : Fin n → Fin n,
        (∀ i j, σ i = σ j → i = j) ∧ (∀ y, ∃ x, σ x = y) ∧
        (∀ i j, A (σ i) (σ j) = WielandtEquality.W_bool n i j)) ∧
    (∀ {n r : Nat} {T : Fin n → Fin n → WielandtProperSCC.Trop} {C : Fin n → Prop}
      (idx : Fin n → Fin r)
      (_hInj : ∀ x y, ¬ C x → ¬ C y → idx x = idx y → x = y)
      (_hNoZeroCyc : ∀ x lc, 1 ≤ lc → ¬ WielandtProperSCC.AvoidsWalk T C x x lc 0)
      (W : Nat) {u v : Fin n} {L : Nat},
      WielandtProperSCC.AvoidsWalk T C u v L W → L + 1 ≤ r * (W + 1)) ∧
    (∀ {n k : Nat} {T : Fin n → Fin n → WielandtProperSCC.Trop} {C : Fin n → Prop}
      (_hn : 3 ≤ n) (_hk1 : 1 ≤ k) (_hkn : k ≤ n - 1)
      (idx : Fin n → Fin (n - k))
      (hInj : ∀ x y, ¬ C x → ¬ C y → idx x = idx y → x = y)
      (hNoZeroCyc : ∀ x lc, 1 ≤ lc → ¬ WielandtProperSCC.AvoidsWalk T C x x lc 0)
      (hReach : Fin n → WielandtProperSCC.Trop)
      (hReachSound : ∀ c v l w, C c → WielandtProperSCC.FinWalk T c v l w →
        match hReach v with | none => False | some D => D ≤ w)
      (hReachBound : ∀ v D, hReach v = some D → D ≤ n - k)
      (hNoUnreachCyc : ∀ v x lc wc l2 w2, hReach v = none → 1 ≤ lc →
        WielandtProperSCC.AvoidsWalk T C x x lc wc → WielandtProperSCC.FinWalk T x v l2 w2 → False)
      (hUpper : ∀ u v D, hReach v = some D → WielandtProperSCC.FinWalk T u v ((n - 1) * (n - 1)) D),
      (∀ u v D, hReach v = some D →
        WielandtProperSCC.FinWalk T u v ((n - 1) * (n - 1)) D ∧
        ∀ W, WielandtProperSCC.FinWalk T u v ((n - 1) * (n - 1)) W → D ≤ W) ∧
      (∀ u v, hReach v = none → ∀ W, ¬ WielandtProperSCC.FinWalk T u v ((n - 1) * (n - 1)) W)) ∧
    ((WielandtProperSCC.W2_a1 ≠ WielandtProperSCC.W2_aInf ∧ WielandtProperSCC.W2_a1 ≠ WielandtProperSCC.W2_b1 ∧
      WielandtProperSCC.W2_a1 ≠ WielandtProperSCC.W2_bInf ∧ WielandtProperSCC.W2_a1 ≠ WielandtProperSCC.Ext2_C1_a ∧
      WielandtProperSCC.W2_a1 ≠ WielandtProperSCC.Ext2_C1_b ∧ WielandtProperSCC.W2_aInf ≠ WielandtProperSCC.W2_b1 ∧
      WielandtProperSCC.W2_aInf ≠ WielandtProperSCC.W2_bInf ∧ WielandtProperSCC.W2_aInf ≠ WielandtProperSCC.Ext2_C1_a ∧
      WielandtProperSCC.W2_aInf ≠ WielandtProperSCC.Ext2_C1_b ∧ WielandtProperSCC.W2_b1 ≠ WielandtProperSCC.W2_bInf ∧
      WielandtProperSCC.W2_b1 ≠ WielandtProperSCC.Ext2_C1_a ∧ WielandtProperSCC.W2_b1 ≠ WielandtProperSCC.Ext2_C1_b ∧
      WielandtProperSCC.W2_bInf ≠ WielandtProperSCC.Ext2_C1_a ∧ WielandtProperSCC.W2_bInf ≠ WielandtProperSCC.Ext2_C1_b ∧
      WielandtProperSCC.Ext2_C1_a ≠ WielandtProperSCC.Ext2_C1_b) ∧
     WielandtProperSCC.stepVec2 WielandtProperSCC.Ext2_C1_a WielandtProperSCC.init_C1_a ≠ WielandtProperSCC.kstar_C1_a ∧
     (∀ v : Fin 2 → WielandtProperSCC.Trop,
        (v ⟨0, by decide⟩ = some 0 ∨ v ⟨1, by decide⟩ = some 0) →
        WielandtProperSCC.stepVec2 WielandtProperSCC.Ext2_C1_a (WielandtProperSCC.stepVec2 WielandtProperSCC.Ext2_C1_a v) =
          WielandtProperSCC.kstar_C1_a)) :=
  @WielandtClassification.tropical_wielandt_classification

-- Kernel axiom audit for all 20 flagship theorems
#print axioms SpohnArch.global_finite_conv_necessary
#print axioms SpohnArch.global_finite_conv_sufficient_arch
#print axioms SpohnArch.global_finite_conv_iff_arch
#print axioms SpohnArch.global_finite_conv_iff_uniform
#print axioms SpohnArch.global_finite_conv_iff_nat
#print axioms SpohnArch.global_finite_conv_iff_qnonneg
#print axioms SpohnArch.lexNat_not_arch
#print axioms SpohnArch.T_nonarch_three_conds
#print axioms SpohnArch.T_nonarch_not_global_conv
#print axioms WielandtEquality.wielandt_primitive_upper
#print axioms WielandtEquality.W_bool_no_walk_sq
#print axioms WielandtEquality.W_bool_walk_sq_of_ne_0_0
#print axioms WielandtEquality.wielandt_equality_iso
#print axioms WielandtProperSCC.avoids_C_walk_weight_ge
#print axioms WielandtProperSCC.proper_scc_upper_arith
#print axioms WielandtProperSCC.proper_scc_converged_at_sq
#print axioms WielandtProperSCC.six_ext2_distinct
#print axioms WielandtProperSCC.Ext2_C1_not_conv_1
#print axioms WielandtProperSCC.Ext2_C1_conv_2
#print axioms WielandtClassification.tropical_wielandt_classification

end SpecCheck
