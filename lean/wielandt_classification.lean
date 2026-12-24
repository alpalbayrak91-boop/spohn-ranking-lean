import WielandtEquality
import WielandtProperSCC

namespace WielandtClassification

/--
Tropical Wielandt classification (self-contained, pure Lean 4 Core):
  (1) n ≥ 3, |C| = n (primitive zero-weight subgraph A): the upper bound (n-g)+(n-1)g ≤ (n-1)^2+1,
      sharpness of W_n (at t = (n-1)^2 there is no walk (0,0); every other pair has one), and
      the equality case (every primitive A not converged at t = (n-1)^2 is isomorphic to W_n).
  (2) n ≥ 3, 1 ≤ |C| ≤ n-1 (proper critical SCC): the weight lower bound L+1 ≤ r*(W+1)
      for walks avoiding C, the arithmetic threshold ≤ (n-1)^2, and full convergence at
      t = (n-1)^2 (so no such kernel is extremal for n ≥ 3).
  (3) The exception n = 2: 6 distinct extremal matrices (4 in the |C| = 2 Wielandt family and
      2 in the |C| = 1 family), with t*(T) = 2 = (2-1)^2 + 1 in the |C| = 1 family.
-/
theorem tropical_wielandt_classification :
    -- (1a) Primitive upper bound: (n-g) + (n-1)*g ≤ t → a t-step walk exists between every (u,v)
    (∀ {n g : Nat} {A : Fin n → Fin n → Bool},
      WielandtEquality.IsPrimitive A → WielandtEquality.HasSimpleCycle A g →
      ∀ u v t, (n - g) + (n - 1) * g ≤ t → WielandtEquality.BoolWalk A u v t)
    ∧
    -- (1b) Sharpness of W_n: for n ≥ 2, no walk (0,0) of length (n-1)^2; one exists for (u,v) ≠ (0,0)
    (∀ {n : Nat} (hn : 2 ≤ n),
      ¬ WielandtEquality.BoolWalk (WielandtEquality.W_bool n)
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
          ((n - 1) * (n - 1))
      ∧
      ∀ u v : Fin n, ¬ (u.val = 0 ∧ v.val = 0) →
        WielandtEquality.BoolWalk (WielandtEquality.W_bool n) u v ((n - 1) * (n - 1)))
    ∧
    -- (1c) Equality case (n ≥ 3): γ(A) = (n-1)^2 + 1 ⇒ A ≅ W_n
    (∀ {n : Nat} (hn : 3 ≤ n) (A : Fin n → Fin n → Bool),
      WielandtEquality.IsPrimitive A →
      (∃ u0 v0 : Fin n, ¬ WielandtEquality.BoolWalk A u0 v0 ((n - 1) * (n - 1))) →
      ∃ σ : Fin n → Fin n,
        (∀ i j, σ i = σ j → i = j) ∧
        (∀ y, ∃ x, σ x = y) ∧
        (∀ i j, A (σ i) (σ j) = WielandtEquality.W_bool n i j))
    ∧
    -- (2a) Graph-level weight lower bound for walks avoiding C
    (∀ {n r : Nat} {T : Fin n → Fin n → WielandtProperSCC.Trop} {C : Fin n → Prop}
      (idx : Fin n → Fin r)
      (_hInj : ∀ x y, ¬ C x → ¬ C y → idx x = idx y → x = y)
      (_hNoZeroCyc : ∀ x lc, 1 ≤ lc → ¬ WielandtProperSCC.AvoidsWalk T C x x lc 0)
      (W : Nat) {u v : Fin n} {L : Nat},
      WielandtProperSCC.AvoidsWalk T C u v L W → L + 1 ≤ r * (W + 1))
    ∧
    -- (2b) Proper critical SCC (n ≥ 3, 1 ≤ k ≤ n-1): full convergence at t = (n-1)^2
    (∀ {n k : Nat} {T : Fin n → Fin n → WielandtProperSCC.Trop} {C : Fin n → Prop}
      (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
      (idx : Fin n → Fin (n - k))
      (hInj : ∀ x y, ¬ C x → ¬ C y → idx x = idx y → x = y)
      (hNoZeroCyc : ∀ x lc, 1 ≤ lc → ¬ WielandtProperSCC.AvoidsWalk T C x x lc 0)
      (hReach : Fin n → WielandtProperSCC.Trop)
      (hReachSound : ∀ c v l w, C c → WielandtProperSCC.FinWalk T c v l w →
        match hReach v with
        | none => False
        | some D => D ≤ w)
      (hReachBound : ∀ v D, hReach v = some D → D ≤ n - k)
      (hNoUnreachCyc : ∀ v x lc wc l2 w2,
        hReach v = none → 1 ≤ lc →
        WielandtProperSCC.AvoidsWalk T C x x lc wc → WielandtProperSCC.FinWalk T x v l2 w2 → False)
      (hUpper : ∀ u v D, hReach v = some D → WielandtProperSCC.FinWalk T u v ((n - 1) * (n - 1)) D),
      (∀ u v D, hReach v = some D →
        WielandtProperSCC.FinWalk T u v ((n - 1) * (n - 1)) D ∧
        ∀ W, WielandtProperSCC.FinWalk T u v ((n - 1) * (n - 1)) W → D ≤ W) ∧
      (∀ u v, hReach v = none → ∀ W, ¬ WielandtProperSCC.FinWalk T u v ((n - 1) * (n - 1)) W))
    ∧
    -- (3) The exception n = 2: 6 distinct extremals, and t*(T) = 2 exactly in the |C| = 1 example
    ((WielandtProperSCC.W2_a1 ≠ WielandtProperSCC.W2_aInf ∧ WielandtProperSCC.W2_a1 ≠ WielandtProperSCC.W2_b1 ∧
      WielandtProperSCC.W2_a1 ≠ WielandtProperSCC.W2_bInf ∧ WielandtProperSCC.W2_a1 ≠ WielandtProperSCC.Ext2_C1_a ∧
      WielandtProperSCC.W2_a1 ≠ WielandtProperSCC.Ext2_C1_b ∧ WielandtProperSCC.W2_aInf ≠ WielandtProperSCC.W2_b1 ∧
      WielandtProperSCC.W2_aInf ≠ WielandtProperSCC.W2_bInf ∧ WielandtProperSCC.W2_aInf ≠ WielandtProperSCC.Ext2_C1_a ∧
      WielandtProperSCC.W2_aInf ≠ WielandtProperSCC.Ext2_C1_b ∧ WielandtProperSCC.W2_b1 ≠ WielandtProperSCC.W2_bInf ∧
      WielandtProperSCC.W2_b1 ≠ WielandtProperSCC.Ext2_C1_a ∧ WielandtProperSCC.W2_b1 ≠ WielandtProperSCC.Ext2_C1_b ∧
      WielandtProperSCC.W2_bInf ≠ WielandtProperSCC.Ext2_C1_a ∧ WielandtProperSCC.W2_bInf ≠ WielandtProperSCC.Ext2_C1_b ∧
      WielandtProperSCC.Ext2_C1_a ≠ WielandtProperSCC.Ext2_C1_b)
     ∧ WielandtProperSCC.stepVec2 WielandtProperSCC.Ext2_C1_a WielandtProperSCC.init_C1_a ≠ WielandtProperSCC.kstar_C1_a
     ∧ (∀ v : Fin 2 → WielandtProperSCC.Trop,
          (v ⟨0, by decide⟩ = some 0 ∨ v ⟨1, by decide⟩ = some 0) →
          WielandtProperSCC.stepVec2 WielandtProperSCC.Ext2_C1_a (WielandtProperSCC.stepVec2 WielandtProperSCC.Ext2_C1_a v) =
            WielandtProperSCC.kstar_C1_a)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ hP hC; exact WielandtEquality.wielandt_primitive_upper hP hC
  · intro _ hn; exact ⟨WielandtEquality.W_bool_no_walk_sq hn, WielandtEquality.W_bool_walk_sq_of_ne_0_0 hn⟩
  · intro _ hn A hP hN; exact WielandtEquality.wielandt_equality_iso hn A hP hN
  · intro _ _ _ _ idx hI hZ W _ _ _ p; exact WielandtProperSCC.avoids_C_walk_weight_ge idx hI hZ W p
  · intro _ _ _ _ hn hk1 hkn idx hI hZ hR hRS hRB hNU hU
    exact WielandtProperSCC.proper_scc_converged_at_sq hn hk1 hkn idx hI hZ hR hRS hRB hNU hU
  · exact ⟨WielandtProperSCC.six_ext2_distinct, WielandtProperSCC.Ext2_C1_not_conv_1, WielandtProperSCC.Ext2_C1_conv_2⟩

#print axioms tropical_wielandt_classification

end WielandtClassification
