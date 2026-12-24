/-
  Combinatorics + `wielandt_primitive_upper` +
  `W_bool_no_walk_sq` + `W_bool_walk_sq_of_ne_0_0` + `wielandt_equality_iso` (n >= 3).
  Pure Lean 4 Core — zero imports, zero sorry.
-/

namespace WielandtEquality

theorem sub1_lt {x m : Nat} (hx : x ≠ 0) (hlt : x < m + 1) : x - 1 < m := by
  cases x with
  | zero => exact absurd rfl hx
  | succ x' => exact Nat.lt_of_succ_lt_succ hlt


theorem sub2_add1 {n : Nat} (hn : 3 ≤ n) : n - 2 + 1 = n - 1 := by
  have h2 : n - 1 - 1 = n - 2 := Nat.sub_sub n 1 1
  rw [← h2]
  exact Nat.sub_add_cancel (Nat.le_sub_of_add_le (Nat.le_trans (Nat.le_succ 2) hn))

theorem mod_add_mod_left (a b n : Nat) : (a % n + b) % n = (a + b) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem mod_add_mod_right (a b n : Nat) : (a + b % n) % n = (a + b) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem sub_sub1 {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) : b - a = (b - 1) - (a - 1) := by
  cases a with
  | zero => exact absurd rfl ha
  | succ a' =>
    cases b with
    | zero => exact absurd rfl hb
    | succ b' => exact Nat.succ_sub_succ b' a'

/-! ### Part 0: Combinatorics on Fin -/

theorem pigeonhole_fin : ∀ (r : Nat) (f : Fin (r + 1) → Fin r),
    ∃ i j : Fin (r + 1), i.val < j.val ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | r + 1, f => by
    let last : Fin (r + 2) := ⟨r + 1, Nat.lt_succ_self (r + 1)⟩
    by_cases hHit : ∃ i : Fin (r + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last
    · rcases hHit with ⟨i, hi⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, i.isLt, hi⟩
    · have hgt_ne : ∀ (i : Fin (r + 1)), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ f last :=
        fun i heq => hHit ⟨i, heq⟩
      have hsub_lt : ∀ (a b : Nat), b < r + 1 → a < b → b - 1 < r := fun a b hb hab => by
        cases b with
        | zero => exact absurd hab (Nat.not_lt_zero a)
        | succ b' => exact Nat.lt_of_succ_lt_succ hb
      let g' : Fin (r + 1) → Fin r := fun i =>
        let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hlt : y.val < (f last).val then
          ⟨y.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (f last).isLt)⟩
        else
          ⟨y.val - 1, hsub_lt (f last).val y.val y.isLt (by
            cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hlt) with
            | inl h => exact h
            | inr h => exact absurd (Fin.ext h.symm) (hgt_ne i))⟩
      rcases pigeonhole_fin r g' with ⟨i, j, hij, hEq⟩
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, ?_⟩
      have hVal : (g' i).val = (g' j).val := congrArg Fin.val hEq
      dsimp only [g'] at hVal
      by_cases hi : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < (f last).val <;>
      by_cases hj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < (f last).val
      · simp only [dif_pos hi, dif_pos hj] at hVal
        exact Fin.ext hVal
      · simp only [dif_pos hi, dif_neg hj] at hVal
        have hjgt : (f last).val < (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
          cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hj) with
          | inl h => exact h
          | inr h => exact absurd (Fin.ext h.symm) (hgt_ne j)
        have h1 : (f last).val ≤ (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val - 1 :=
          Nat.le_sub_one_of_lt hjgt
        exact absurd (Nat.lt_of_le_of_lt h1 (hVal ▸ hi)) (Nat.lt_irrefl _)
      · simp only [dif_neg hi, dif_pos hj] at hVal
        have higt : (f last).val < (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val := by
          cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hi) with
          | inl h => exact h
          | inr h => exact absurd (Fin.ext h.symm) (hgt_ne i)
        have h1 : (f last).val ≤ (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val - 1 :=
          Nat.le_sub_one_of_lt higt
        exact absurd (Nat.lt_of_le_of_lt h1 (hVal.symm ▸ hj)) (Nat.lt_irrefl _)
      · simp only [dif_neg hi, dif_neg hj] at hVal
        have higt : (f last).val < (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val := by
          cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hi) with
          | inl h => exact h
          | inr h => exact absurd (Fin.ext h.symm) (hgt_ne i)
        have hjgt : (f last).val < (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
          cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hj) with
          | inl h => exact h
          | inr h => exact absurd (Fin.ext h.symm) (hgt_ne j)
        have hi1 : 1 ≤ (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val :=
          Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) higt)
        have hj1 : 1 ≤ (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val :=
          Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hjgt)
        have hEqNat : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val =
                      (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
          have := congrArg (· + 1) hVal
          rw [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hj1] at this
          exact this
        exact Fin.ext hEqNat

theorem inj_le_of_fin {c n : Nat} (f : Fin c → Fin n)
    (hInj : ∀ i j, f i = f j → i = j) : c ≤ n := by
  by_cases h : c ≤ n
  · exact h
  · exfalso
    have hgt : n + 1 ≤ c := Nat.succ_le_of_lt (Nat.lt_of_not_le h)
    let f' : Fin (n + 1) → Fin n := fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hgt⟩
    rcases pigeonhole_fin n f' with ⟨i, j, hij, hEq⟩
    have hFinEq := hInj ⟨i.val, Nat.lt_of_lt_of_le i.isLt hgt⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hgt⟩ hEq
    have hValEq : i.val = j.val := congrArg (Fin.val (n := c)) hFinEq
    exact Nat.ne_of_lt hij hValEq

theorem surj_of_inj_fin : ∀ {n : Nat} (f : Fin n → Fin n),
    (∀ i j, f i = f j → i = j) → ∀ y : Fin n, ∃ x : Fin n, f x = y
  | 0, _, _, y => Fin.elim0 y
  | n + 1, f, hInj, y => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    by_cases hy : y = f last
    · exact ⟨last, hy.symm⟩
    · have hne_last : ∀ i : Fin n, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ f last := by
        intro i heq
        have hEq := hInj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last heq
        exact Nat.ne_of_lt i.isLt (congrArg Fin.val hEq)
      have hsub_lt : ∀ (a b : Nat), b < n + 1 → a < b → b - 1 < n := fun a b hb hab => by
        cases b with
        | zero => exact absurd hab (Nat.not_lt_zero a)
        | succ b' => exact Nat.lt_of_succ_lt_succ hb
      let punch : (z : Fin (n + 1)) → z ≠ f last → Fin n := fun z hz =>
        if hlt : z.val < (f last).val then
          ⟨z.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (f last).isLt)⟩
        else
          ⟨z.val - 1, hsub_lt (f last).val z.val z.isLt (by
            cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hlt) with
            | inl h => exact h
            | inr h => exact absurd (Fin.ext h.symm) hz)⟩
      have hpunch_inj : ∀ z1 z2 hz1 hz2, punch z1 hz1 = punch z2 hz2 → z1 = z2 := by
        intro z1 z2 hz1 hz2 hEq
        have hVal := congrArg Fin.val hEq
        dsimp only [punch] at hVal
        by_cases h1 : z1.val < (f last).val <;> by_cases h2 : z2.val < (f last).val
        · simp only [dif_pos h1, dif_pos h2] at hVal; exact Fin.ext hVal
        · simp only [dif_pos h1, dif_neg h2] at hVal
          have h2gt : (f last).val < z2.val := by
            cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h2) with
            | inl h => exact h | inr h => exact absurd (Fin.ext h.symm) hz2
          exact absurd (Nat.lt_of_le_of_lt (Nat.le_sub_one_of_lt h2gt) (hVal ▸ h1)) (Nat.lt_irrefl _)
        · simp only [dif_neg h1, dif_pos h2] at hVal
          have h1gt : (f last).val < z1.val := by
            cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h1) with
            | inl h => exact h | inr h => exact absurd (Fin.ext h.symm) hz1
          exact absurd (Nat.lt_of_le_of_lt (Nat.le_sub_one_of_lt h1gt) (hVal.symm ▸ h2)) (Nat.lt_irrefl _)
        · simp only [dif_neg h1, dif_neg h2] at hVal
          have h1gt : (f last).val < z1.val := by
            cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h1) with
            | inl h => exact h | inr h => exact absurd (Fin.ext h.symm) hz1
          have h2gt : (f last).val < z2.val := by
            cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h2) with
            | inl h => exact h | inr h => exact absurd (Fin.ext h.symm) hz2
          have := congrArg (· + 1) hVal
          rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h1gt)),
              Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h2gt))] at this
          exact Fin.ext this
      let g : Fin n → Fin n := fun i => punch (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (hne_last i)
      have hg_inj : ∀ i j, g i = g j → i = j := by
        intro i j hEq
        have hfEq := hpunch_inj _ _ (hne_last i) (hne_last j) hEq
        have hIdx := hInj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hfEq
        exact Fin.ext (congrArg (Fin.val (n := n + 1)) hIdx)
      rcases surj_of_inj_fin g hg_inj (punch y hy) with ⟨x, hx⟩
      exact ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, hpunch_inj _ _ (hne_last x) hy hx⟩

theorem sylvester_consec (m k : Nat) (hm : 1 ≤ m) (hk : m * (m - 1) ≤ k) :
    ∃ a b : Nat, k = a * (m + 1) + b * m := by
  have hm0 : 0 < m := hm
  let q := k / m
  let r := k % m
  have hr_lt : r < m := Nat.mod_lt k hm0
  have hdiv : m * q + r = k := Nat.div_add_mod k m
  have hq_ge : m - 1 ≤ q := by
    have hmul : m * (m - 1) / m ≤ k / m := Nat.div_le_div_right hk
    rw [Nat.mul_div_right (m - 1) hm0] at hmul
    exact hmul
  have hr_le_q : r ≤ q := Nat.le_trans (Nat.le_sub_one_of_lt hr_lt) hq_ge
  refine ⟨r, q - r, ?_⟩
  calc
    k = m * q + r := hdiv.symm
    _ = q * m + r := by rw [Nat.mul_comm]
    _ = (r + (q - r)) * m + r := by rw [Nat.add_sub_of_le hr_le_q]
    _ = r * m + (q - r) * m + r := by rw [Nat.add_mul]
    _ = r * m + r + (q - r) * m := by rw [Nat.add_right_comm]
    _ = r * (m + 1) + (q - r) * m := by rw [Nat.mul_succ]

/-! ### Part 1: Boolean Digraph Walks, Primitivity, Wielandt Upper Bound, W_bool -/

inductive BoolWalk {n : Nat} (A : Fin n → Fin n → Bool) : Fin n → Fin n → Nat → Prop where
  | nil (u : Fin n) : BoolWalk A u u 0
  | cons {u v w : Fin n} {l : Nat} : A u v = true → BoolWalk A v w l → BoolWalk A u w (l + 1)

theorem BoolWalk.append {n : Nat} {A : Fin n → Fin n → Bool} {u v w : Fin n} {l1 l2 : Nat}
    (p : BoolWalk A u v l1) (q : BoolWalk A v w l2) : BoolWalk A u w (l1 + l2) := by
  induction p with
  | nil _ => rw [Nat.zero_add]; exact q
  | cons he _ ih => rw [Nat.add_right_comm]; exact BoolWalk.cons he (ih q)

theorem BoolWalk.repeat_cycle {n : Nat} {A : Fin n → Fin n → Bool} {u : Fin n} {c : Nat}
    (cyc : BoolWalk A u u c) : ∀ k : Nat, BoolWalk A u u (k * c)
  | 0 => by rw [Nat.zero_mul]; exact BoolWalk.nil u
  | k + 1 => by
    rw [Nat.succ_mul]
    exact (BoolWalk.repeat_cycle cyc k).append cyc

theorem BoolWalk.exists_seq {n : Nat} {A : Fin n → Fin n → Bool} {u v : Fin n} {l : Nat}
    (p : BoolWalk A u v l) :
    ∃ seq : Fin (l + 1) → Fin n,
      seq ⟨0, Nat.zero_lt_succ l⟩ = u ∧
      seq ⟨l, Nat.lt_succ_self l⟩ = v ∧
      (∀ i : Fin l, A (seq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                      (seq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = true) ∧
      (∀ i j : Fin (l + 1), i.val ≤ j.val → BoolWalk A (seq i) (seq j) (j.val - i.val)) := by
  induction p with
  | nil u =>
    refine ⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i, ?_⟩
    intro i j _
    have hi0 := Nat.lt_one_iff.mp i.isLt
    have hj0 := Nat.lt_one_iff.mp j.isLt
    rw [hi0, hj0, Nat.sub_self]
    exact BoolWalk.nil u
  | @cons u v' w' l he rest ih =>
    rcases ih with ⟨seq, h0, hlast, hedge, hsub⟩
    let seq' : Fin (l + 2) → Fin n := fun i =>
      if h : i.val = 0 then u else seq ⟨i.val - 1, sub1_lt h i.isLt⟩
    refine ⟨seq', by simp [seq'], ?_, ?_, ?_⟩
    · simp only [seq', dif_neg (Nat.succ_ne_zero l)]
      exact hlast
    · intro i
      by_cases hi : i.val = 0
      · simp only [seq', dif_pos hi, dif_neg (Nat.succ_ne_zero i.val)]
        have h1 : i.val + 1 - 1 = 0 := by rw [hi]
        have hEq : seq ⟨i.val + 1 - 1, sub1_lt (Nat.succ_ne_zero i.val) (Nat.succ_lt_succ i.isLt)⟩ = v' := by
          have : (⟨i.val + 1 - 1, sub1_lt (Nat.succ_ne_zero i.val) (Nat.succ_lt_succ i.isLt)⟩ : Fin (l + 1)) = ⟨0, Nat.zero_lt_succ l⟩ :=
            Fin.ext h1
          rw [this, h0]
        rw [hEq]; exact he
      · simp only [seq', dif_neg hi, dif_neg (Nat.succ_ne_zero i.val)]
        have hi1 : i.val - 1 < l := sub1_lt hi i.isLt
        have hstep := hedge ⟨i.val - 1, hi1⟩
        have hsucc : (i.val - 1) + 1 = i.val + 1 - 1 := by
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi), Nat.add_sub_cancel]
        have hFinEq : (⟨(i.val - 1) + 1, Nat.succ_lt_succ hi1⟩ : Fin (l + 1)) =
                      ⟨i.val + 1 - 1, sub1_lt (Nat.succ_ne_zero i.val) (Nat.succ_lt_succ i.isLt)⟩ :=
          Fin.ext hsucc
        rw [← hFinEq]; exact hstep
    · intro i j hij
      by_cases hi : i.val = 0
      · by_cases hj : j.val = 0
        · simp only [seq', dif_pos hi, dif_pos hj]; rw [hi, hj, Nat.sub_self]; exact BoolWalk.nil u
        · simp only [seq', dif_pos hi, dif_neg hj]
          let j' : Fin (l + 1) := ⟨j.val - 1, sub1_lt hj j.isLt⟩
          have hw := hsub ⟨0, Nat.zero_lt_succ l⟩ j' (Nat.zero_le _)
          rw [h0, Nat.sub_zero] at hw
          have hlen : j.val - i.val = j'.val + 1 := by
            rw [hi, Nat.sub_zero]; exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)).symm
          rw [hlen]; exact BoolWalk.cons he hw
      · have hj : j.val ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hi) hij)
        simp only [seq', dif_neg hi, dif_neg hj]
        let i' : Fin (l + 1) := ⟨i.val - 1, sub1_lt hi i.isLt⟩
        let j' : Fin (l + 1) := ⟨j.val - 1, sub1_lt hj j.isLt⟩
        have hw := hsub i' j' (Nat.sub_le_sub_right hij 1)
        have hdiff : j.val - i.val = j'.val - i'.val := sub_sub1 hi hj
        rw [hdiff]; exact hw

-- Cleaner definition without dependent ‹_›:
def HasSimpleCycle {n : Nat} (A : Fin n → Fin n → Bool) (c : Nat) : Prop :=
  ∃ (hc : 1 ≤ c) (seq : Fin c → Fin n),
    (∀ i j, seq i = seq j → i = j) ∧
    (∀ i : Fin c, A (seq i) (seq ⟨(i.val + 1) % c, Nat.mod_lt _ hc⟩) = true)

/-- If every simple cycle length is divisible by d, then every closed walk length is divisible by d. -/
theorem closed_walk_dvd_of_simple_dvd {n : Nat} {A : Fin n → Fin n → Bool} {d : Nat}
    (hSimp : ∀ c, HasSimpleCycle A c → d ∣ c) :
    ∀ (L : Nat) (u : Fin n), BoolWalk A u u L → d ∣ L := by
  intro L
  refine Nat.strongRecOn (motive := fun L => ∀ u, BoolWalk A u u L → d ∣ L) L ?_
  intro L ih u p
  cases L with
  | zero => exact Nat.dvd_zero d
  | succ L' =>
    rcases p.exists_seq with ⟨seq, h0, hlast, hedge, hsub⟩
    let s : Fin (L' + 1) → Fin n := fun i => seq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    by_cases hInj : ∀ i j : Fin (L' + 1), s i = s j → i = j
    · -- p itself is a simple cycle of length L' + 1!
      apply hSimp (L' + 1)
      refine ⟨Nat.succ_pos L', s, hInj, ?_⟩
      intro i
      by_cases hEnd : i.val + 1 = L' + 1
      · have hMod : (i.val + 1) % (L' + 1) = 0 := by rw [hEnd, Nat.mod_self]
        have hEq0 : s ⟨(i.val + 1) % (L' + 1), Nat.mod_lt _ (Nat.succ_pos L')⟩ = seq ⟨L' + 1, Nat.lt_succ_self _⟩ := by
          dsimp [s]
          have h1 : (⟨(i.val + 1) % (L' + 1), Nat.lt_succ_of_lt (Nat.mod_lt _ (Nat.succ_pos L'))⟩ : Fin (L' + 2)) = ⟨0, Nat.zero_lt_succ _⟩ :=
            Fin.ext hMod
          rw [h1, h0, hlast]
        rw [hEq0]
        have hEdge := hedge i
        have hIdx : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (L' + 2)) = ⟨L' + 1, Nat.lt_succ_self _⟩ := Fin.ext hEnd
        rw [hIdx] at hEdge
        exact hEdge
      · have hLt : i.val + 1 < L' + 1 := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.isLt) hEnd
        have hMod : (i.val + 1) % (L' + 1) = i.val + 1 := Nat.mod_eq_of_lt hLt
        have hEq : s ⟨(i.val + 1) % (L' + 1), Nat.mod_lt _ (Nat.succ_pos L')⟩ = seq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
          dsimp [s]; congr 1; exact Fin.ext hMod
        rw [hEq]
        exact hedge i
    · -- Not injective on Fin (L' + 1): find i < j < L' + 1 with s i = s j
      have hNotAll : ∃ i j : Fin (L' + 1), i.val < j.val ∧ s i = s j := by
        apply Classical.byContradiction; intro hNo
        apply hInj
        intro i j hij
        cases Nat.lt_trichotomy i.val j.val with
        | inl hlt => exact absurd ⟨i, j, hlt, hij⟩ hNo
        | inr hrest =>
          cases hrest with
          | inl heq => exact Fin.ext heq
          | inr hgt => exact absurd ⟨j, i, hgt, hij.symm⟩ hNo
      rcases hNotAll with ⟨i, j, hij, hsEq⟩
      let i' : Fin (L' + 2) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let j' : Fin (L' + 2) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      let endIdx : Fin (L' + 2) := ⟨L' + 1, Nat.lt_succ_self _⟩
      -- Subwalk 1: i -> j (closed walk of length j - i < L' + 1)
      have hw1 : BoolWalk A (seq i') (seq i') (j.val - i.val) := by
        have w := hsub i' j' (Nat.le_of_lt hij)
        have : seq j' = seq i' := hsEq.symm
        rw [this] at w
        exact w
      have hlen1_lt : j.val - i.val < L' + 1 :=
        Nat.lt_of_le_of_lt (Nat.sub_le j.val i.val) j.isLt
      have hd1 : d ∣ (j.val - i.val) := ih (j.val - i.val) hlen1_lt (seq i') hw1
      -- Subwalk 2: 0 -> i ++ j -> L'+1 (closed walk of length i + (L'+1 - j) < L' + 1)
      have hw_pre : BoolWalk A u (seq i') i.val := by
        have w := hsub ⟨0, Nat.zero_lt_succ _⟩ i' (Nat.zero_le _)
        rw [h0, Nat.sub_zero] at w
        exact w
      have hw_suf : BoolWalk A (seq i') u (L' + 1 - j.val) := by
        have w := hsub j' endIdx (Nat.le_of_lt j.isLt)
        rw [hlast] at w
        have : seq j' = seq i' := hsEq.symm
        rw [this] at w
        exact w
      have hw2 : BoolWalk A u u (i.val + (L' + 1 - j.val)) := hw_pre.append hw_suf
      have hsum : (j.val - i.val) + (i.val + (L' + 1 - j.val)) = L' + 1 := by
        rw [← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hij), Nat.add_sub_of_le (Nat.le_of_lt j.isLt)]
      have hlen2_lt : i.val + (L' + 1 - j.val) < L' + 1 := by
        have hpos : 0 < j.val - i.val := Nat.sub_pos_of_lt hij
        exact Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_left hpos) hsum
      have hd2 : d ∣ (i.val + (L' + 1 - j.val)) := ih _ hlen2_lt u hw2
      rw [← hsum]
      exact Nat.dvd_add hd1 hd2

/-- Definition of primitive Boolean matrix: ∃ M, ∀ u v t ≥ M, BoolWalk A u v t. -/
def IsPrimitive {n : Nat} (A : Fin n → Fin n → Bool) : Prop :=
  ∃ M : Nat, ∀ u v t, M ≤ t → BoolWalk A u v t

/-- Shortest walk to a set S: if some walk of length l reaches S, there is a walk of length <= n - |S|
    (actually simpler: if every vertex reaches a cycle C0 of length g, shortest walk to C0 has length <= n - g). -/
theorem exists_short_walk_to_cycle {n g : Nat} {A : Fin n → Fin n → Bool}
    (hg : 1 ≤ g) (cyc : Fin g → Fin n) (hCycInj : ∀ i j, cyc i = cyc j → i = j)
    (u : Fin n) (hReach : ∃ l : Nat, ∃ j : Fin g, BoolWalk A u (cyc j) l) :
    ∃ l : Nat, ∃ j : Fin g, l ≤ n - g ∧ BoolWalk A u (cyc j) l := by
  -- Use WellFounded minimum on l
  have hEx : ∃ l, ∃ j : Fin g, BoolWalk A u (cyc j) l := hReach
  -- Pick minimal l by strong induction on an existing l
  suffices hMin : ∀ L, (∃ j : Fin g, BoolWalk A u (cyc j) L) →
      ∃ l j, l ≤ n - g ∧ BoolWalk A u (cyc j) l by
    rcases hEx with ⟨L, hL⟩; exact hMin L hL
  intro L
  refine Nat.strongRecOn (motive := fun L => (∃ j : Fin g, BoolWalk A u (cyc j) L) →
      ∃ l j, l ≤ n - g ∧ BoolWalk A u (cyc j) l) L ?_
  intro L ih ⟨j0, p⟩
  by_cases hLe : L ≤ n - g
  · exact ⟨L, j0, hLe, p⟩
  · -- L > n - g, so L + g >= n + 1. Consider the L vertices seq 0..L-1 and the g vertices cyc 0..g-1!
    rcases p.exists_seq with ⟨seq, h0, hlast, _, hsub⟩
    -- If any seq i (i < L) is in cyc, we get a strictly shorter walk!
    by_cases hHit : ∃ i : Fin L, ∃ j : Fin g, seq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = cyc j
    · rcases hHit with ⟨i, j, hij⟩
      have hw := hsub ⟨0, Nat.zero_lt_succ L⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (Nat.zero_le _)
      rw [h0, Nat.sub_zero, hij] at hw
      exact ih i.val i.isLt ⟨j, hw⟩
    · -- None of seq 0..L-1 is in cyc. Also L + g >= n + 1!
      -- Map Fin (L + g) -> Fin n: first L go to seq i, last g go to cyc j.
      have hgt : n + 1 ≤ L + g := by
        have h1 : n - g < L := Nat.lt_of_not_le hLe
        have hgn : g ≤ n := inj_le_of_fin cyc hCycInj
        have h2 : n < L + g := by
          have := Nat.add_lt_add_right h1 g
          rwa [Nat.sub_add_cancel hgn] at this
        exact Nat.succ_le_of_lt h2
      let f : Fin (n + 1) → Fin n := fun idx =>
        if h : idx.val < L then seq ⟨idx.val, Nat.lt_succ_of_lt h⟩
        else cyc ⟨idx.val - L, by
          have hlt : idx.val < L + g := Nat.lt_of_lt_of_le idx.isLt hgt
          exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.add_comm L g ▸ hlt)⟩
      rcases pigeonhole_fin n f with ⟨a, b, hab, hEq⟩
      by_cases ha : a.val < L <;> by_cases hb : b.val < L
      · -- Both in seq: shortcut the loop a..b!
        simp only [f, dif_pos ha, dif_pos hb] at hEq
        let a' : Fin (L + 1) := ⟨a.val, Nat.lt_succ_of_lt ha⟩
        let b' : Fin (L + 1) := ⟨b.val, Nat.lt_succ_of_lt hb⟩
        let endIdx : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
        have w1 := hsub ⟨0, Nat.zero_lt_succ L⟩ a' (Nat.zero_le _)
        rw [h0, Nat.sub_zero] at w1
        have w2 := hsub b' endIdx (Nat.le_of_lt hb)
        rw [hlast, ← hEq] at w2
        have hshort := w1.append w2
        have hlt : a.val + (L - b.val) < L := by
          have hsum : (b.val - a.val) + (a.val + (L - b.val)) = L := by
            rw [← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hab), Nat.add_sub_of_le (Nat.le_of_lt hb)]
          exact Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_left (Nat.sub_pos_of_lt hab)) hsum
        exact ih _ hlt ⟨j0, hshort⟩
      · -- a in seq, b in cyc: contradicts hHit!
        simp only [f, dif_pos ha, dif_neg hb] at hEq
        exact absurd ⟨⟨a.val, ha⟩, _, hEq⟩ hHit
      · -- a >= L, b < L: contradicts a < b!
        exact absurd (Nat.lt_trans hab hb) ha
      · -- Both in cyc: contradicts hCycInj!
        simp only [f, dif_neg ha, dif_neg hb] at hEq
        have hIdxEq := hCycInj _ _ hEq
        have hSubEq : a.val - L = b.val - L := congrArg Fin.val hIdxEq
        have hValEq : a.val = b.val := by
          have := congrArg (· + L) hSubEq
          rwa [Nat.sub_add_cancel (Nat.le_of_not_lt ha), Nat.sub_add_cancel (Nat.le_of_not_lt hb)] at this
        exact absurd hValEq (Nat.ne_of_lt hab)

/-- Walk in A^g of length k has length k * g in A; shortest such walk has k <= n - 1. -/
theorem exists_short_g_walk {n g : Nat} {A : Fin n → Fin n → Bool}
    (u v : Fin n) (hReach : ∃ k, BoolWalk A u v (k * g)) :
    ∃ k, k ≤ n - 1 ∧ BoolWalk A u v (k * g) := by
  suffices hMin : ∀ K, BoolWalk A u v (K * g) → ∃ k, k ≤ n - 1 ∧ BoolWalk A u v (k * g) by
    rcases hReach with ⟨K, hK⟩; exact hMin K hK
  intro K
  refine Nat.strongRecOn (motive := fun K => BoolWalk A u v (K * g) → ∃ k, k ≤ n - 1 ∧ BoolWalk A u v (k * g)) K ?_
  intro K ih p
  by_cases hLe : K ≤ n - 1
  · exact ⟨K, hLe, p⟩
  · -- K >= n, so K + 1 >= n + 1 checkpoints at multiples of g
    have hKn : n ≤ K := by
      cases n with
      | zero => exact Fin.elim0 u
      | succ n' => exact Nat.succ_le_of_lt (Nat.lt_of_not_le hLe)
    rcases p.exists_seq with ⟨seq, h0, hlast, _, hsub⟩
    let f : Fin (n + 1) → Fin n := fun i =>
      seq ⟨i.val * g, Nat.lt_succ_of_le (Nat.mul_le_mul_right g (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hKn))⟩
    rcases pigeonhole_fin n f with ⟨a, b, hab, hEq⟩
    let a' : Fin (K * g + 1) := ⟨a.val * g, Nat.lt_succ_of_le (Nat.mul_le_mul_right g (Nat.le_trans (Nat.le_of_lt_succ a.isLt) hKn))⟩
    let b' : Fin (K * g + 1) := ⟨b.val * g, Nat.lt_succ_of_le (Nat.mul_le_mul_right g (Nat.le_trans (Nat.le_of_lt_succ b.isLt) hKn))⟩
    let endIdx : Fin (K * g + 1) := ⟨K * g, Nat.lt_succ_self _⟩
    have w1 := hsub ⟨0, Nat.zero_lt_succ _⟩ a' (Nat.zero_le _)
    rw [h0, Nat.sub_zero] at w1
    have w2 := hsub b' endIdx (Nat.mul_le_mul_right g (Nat.le_trans (Nat.le_of_lt_succ b.isLt) hKn))
    dsimp only [f] at hEq; rw [hlast, ← hEq] at w2
    have hshort := w1.append w2
    have hlen : a.val * g + (K * g - b.val * g) = (a.val + (K - b.val)) * g := by
      rw [← Nat.sub_mul, ← Nat.add_mul]
    rw [hlen] at hshort
    have hKlt : a.val + (K - b.val) < K := by
      have hbK : b.val ≤ K := Nat.le_trans (Nat.le_of_lt_succ b.isLt) hKn
      have hsum : (b.val - a.val) + (a.val + (K - b.val)) = K := by
        rw [← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hab), Nat.add_sub_of_le hbK]
      exact Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_left (Nat.sub_pos_of_lt hab)) hsum
    exact ih _ hKlt hshort

/-- Walking around a simple cycle of length g for s steps. -/
theorem cycle_walk {n g : Nat} {A : Fin n → Fin n → Bool}
    (hg : 1 ≤ g) (cyc : Fin g → Fin n)
    (hEdge : ∀ i : Fin g, A (cyc i) (cyc ⟨(i.val + 1) % g, Nat.mod_lt _ hg⟩) = true) :
    ∀ (s : Nat) (i : Fin g), BoolWalk A (cyc i) (cyc ⟨(i.val + s) % g, Nat.mod_lt _ hg⟩) s
  | 0, i => by
    have : (⟨(i.val + 0) % g, Nat.mod_lt _ hg⟩ : Fin g) = i := Fin.ext (by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt i.isLt)
    rw [this]; exact BoolWalk.nil _
  | s + 1, i => by
    let nxt : Fin g := ⟨(i.val + 1) % g, Nat.mod_lt _ hg⟩
    have w := BoolWalk.cons (hEdge i) (cycle_walk hg cyc hEdge s nxt)
    have hMod : ((i.val + 1) % g + s) % g = (i.val + (s + 1)) % g := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 s]
    have hFin : (⟨(nxt.val + s) % g, Nat.mod_lt _ hg⟩ : Fin g) = ⟨(i.val + (s + 1)) % g, Nat.mod_lt _ hg⟩ :=
      Fin.ext hMod
    rw [hFin] at w
    exact w

/-- Wielandt upper bound for primitive A with a simple cycle of length g:
    every pair (u, v) has a walk of every length t >= (n - g) + (n - 1) * g. -/
theorem wielandt_primitive_upper {n g : Nat} {A : Fin n → Fin n → Bool}
    (hPrim : IsPrimitive A) (hCyc : HasSimpleCycle A g) :
    ∀ u v t, (n - g) + (n - 1) * g ≤ t → BoolWalk A u v t := by
  rcases hCyc with ⟨hg, cyc, hCycInj, hEdge⟩
  rcases hPrim with ⟨M, hM⟩
  intro u v t ht
  -- Step 1: u reaches cyc in l1 <= n - g steps
  have hReachC : ∃ l : Nat, ∃ j : Fin g, BoolWalk A u (cyc j) l :=
    ⟨M, ⟨0, hg⟩, hM u (cyc ⟨0, hg⟩) M (Nat.le_refl M)⟩
  rcases exists_short_walk_to_cycle hg cyc hCycInj u hReachC with ⟨l1, j0, hl1, w1⟩
  -- Step 2: advance along cyc to reach exact remaining time (n - 1) * g
  let rem := t - (n - 1) * g
  have hrem_ge : l1 ≤ rem := by
    have h1 : n - g ≤ rem := Nat.le_sub_of_add_le ht
    exact Nat.le_trans hl1 h1
  let s := rem - l1
  have w2 := cycle_walk hg cyc hEdge s j0
  let j1 : Fin g := ⟨(j0.val + s) % g, Nat.mod_lt _ hg⟩
  -- Step 3: j1 reaches v in k * g steps with k <= n - 1
  have hReachG : ∃ k, BoolWalk A (cyc j1) v (k * g) :=
    ⟨M, hM (cyc j1) v (M * g) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one M).symm) (Nat.mul_le_mul_left M hg))⟩
  rcases exists_short_g_walk (cyc j1) v hReachG with ⟨k, hk, w3⟩
  -- Step 4: spend (n - 1 - k) * g extra steps looping at cyc j1
  have hloop1 : BoolWalk A (cyc j1) (cyc j1) g := by
    have w := cycle_walk hg cyc hEdge g j1
    have hMod : (j1.val + g) % g = j1.val := by rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt j1.isLt
    have hFin : (⟨(j1.val + g) % g, Nat.mod_lt _ hg⟩ : Fin g) = j1 := Fin.ext hMod
    rw [hFin] at w; exact w
  have wloop := hloop1.repeat_cycle (n - 1 - k)
  have wAll := ((w1.append w2).append wloop).append w3
  have hLen : l1 + s + (n - 1 - k) * g + k * g = t := by
    have h1 : l1 + s = rem := Nat.add_sub_of_le hrem_ge
    have h2 : (n - 1 - k) * g + k * g = (n - 1) * g := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hk]
    rw [h1, Nat.add_assoc, h2]
    exact Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left _ _) ht)
  rw [hLen] at wAll
  exact wAll

/-! ### Part 1b: Wielandt matrix W_bool and its exact exponent (n-1)^2 + 1 -/

def W_bool (n : Nat) (i j : Fin n) : Bool :=
  decide (j.val = (i.val + 1) % n ∨ (i.val = n - 1 ∧ j.val = 1))

theorem W_bool_step_next {n : Nat} (hn : 1 ≤ n) (i : Fin n) :
    W_bool n i ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ = true := by
  simp [W_bool]

theorem W_bool_step_short {n : Nat} (hn : 2 ≤ n) :
    W_bool n ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_one⟩
             ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩ = true := by
  simp [W_bool]

/-- Walk along the Hamiltonian cycle of W_bool for s steps. -/
theorem W_bool_ham_walk {n : Nat} (hn : 1 ≤ n) :
    ∀ (s : Nat) (i : Fin n), BoolWalk (W_bool n) i ⟨(i.val + s) % n, Nat.mod_lt _ hn⟩ s
  | 0, i => by
    have : (⟨(i.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = i :=
      Fin.ext (by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt i.isLt)
    rw [this]; exact BoolWalk.nil i
  | s + 1, i => by
    let nxt : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
    have w := BoolWalk.cons (W_bool_step_next hn i) (W_bool_ham_walk hn s nxt)
    have hMod : ((i.val + 1) % n + s) % n = (i.val + (s + 1)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 s]
    have hFin : (⟨(nxt.val + s) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨(i.val + (s + 1)) % n, Nat.mod_lt _ hn⟩ :=
      Fin.ext hMod
    rw [hFin] at w; exact w

/-- Every nonzero vertex x in W_bool n lies on both an (n-1)-cycle and an n-cycle. -/
theorem W_bool_cycle_n_minus_1 {n : Nat} (hn : 2 ≤ n) (x : Fin n) (hx : x.val ≠ 0) :
    BoolWalk (W_bool n) x x (n - 1) := by
  have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_succ 1) hn
  have h1x : 1 ≤ x.val := Nat.pos_of_ne_zero hx
  have hxle : x.val ≤ n - 1 := Nat.le_sub_one_of_lt x.isLt
  -- x -> n - 1 (length n - 1 - x.val), then n - 1 -> 1 (length 1), then 1 -> x (length x.val - 1)
  have w1 := W_bool_ham_walk hn1 (n - 1 - x.val) x
  have hMod1 : (x.val + (n - 1 - x.val)) % n = n - 1 := by
    rw [Nat.add_sub_of_le hxle]
    exact Nat.mod_eq_of_lt (Nat.sub_lt hn1 Nat.zero_lt_one)
  have hFin1 : (⟨(x.val + (n - 1 - x.val)) % n, Nat.mod_lt _ hn1⟩ : Fin n) =
               ⟨n - 1, Nat.sub_lt hn1 Nat.zero_lt_one⟩ := Fin.ext hMod1
  rw [hFin1] at w1
  have w2 := W_bool_ham_walk hn1 (x.val - 1) ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩
  have hMod2 : (1 + (x.val - 1)) % n = x.val := by
    rw [Nat.add_comm, Nat.sub_add_cancel h1x]; exact Nat.mod_eq_of_lt x.isLt
  have hFin2 : (⟨(1 + (x.val - 1)) % n, Nat.mod_lt _ hn1⟩ : Fin n) = x := Fin.ext hMod2
  rw [hFin2] at w2
  have wAll := w1.append (BoolWalk.cons (W_bool_step_short hn) w2)
  have hLen : (n - 1 - x.val) + ((x.val - 1) + 1) = n - 1 := by
    rw [Nat.sub_add_cancel h1x, Nat.sub_add_cancel hxle]
  rw [hLen] at wAll; exact wAll

theorem W_bool_cycle_n {n : Nat} (hn : 1 ≤ n) (x : Fin n) : BoolWalk (W_bool n) x x n := by
  have w := W_bool_ham_walk hn n x
  have hMod : (x.val + n) % n = x.val := by rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt x.isLt
  have hFin : (⟨(x.val + n) % n, Nat.mod_lt _ hn⟩ : Fin n) = x := Fin.ext hMod
  rw [hFin] at w; exact w

theorem W_bool_walk_sq_of_ne_0_0 {n : Nat} (hn : 2 ≤ n) (u v : Fin n)
    (hne : ¬ (u.val = 0 ∧ v.val = 0)) :
    BoolWalk (W_bool n) u v ((n - 1) * (n - 1)) := by
  have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_succ 1) hn
  have hm1 : 1 ≤ n - 1 := Nat.le_sub_of_add_le hn
  have hSq : (n - 1) * (n - 1) = (n - 1) * (n - 2) + (n - 1) := by
    have hsub1 : n - 2 + 1 = n - 1 := Nat.sub_add_cancel hm1
    calc (n - 1) * (n - 1) = (n - 1) * (n - 2 + 1) := congrArg ((n - 1) * ·) hsub1.symm
      _ = (n - 1) * (n - 2) + (n - 1) := Nat.mul_succ (n - 1) (n - 2)
  by_cases hu : u.val = 0
  · have hv : v.val ≠ 0 := fun hv0 => hne ⟨hu, hv0⟩
    -- 0 -> v in v.val <= n - 1 steps, then loop at v for (n-1)^2 - v.val >= (n-1)(n-2) steps
    have w1 := W_bool_ham_walk hn1 v.val u
    have hFin1 : (⟨(u.val + v.val) % n, Nat.mod_lt _ hn1⟩ : Fin n) = v :=
      Fin.ext (by rw [hu, Nat.zero_add]; exact Nat.mod_eq_of_lt v.isLt)
    rw [hFin1] at w1
    have hvle : v.val ≤ n - 1 := Nat.le_sub_one_of_lt v.isLt
    have hrem : (n - 1) * (n - 2) ≤ (n - 1) * (n - 1) - v.val := by
      rw [hSq]
      have h1 : (n - 1) * (n - 2) + v.val ≤ (n - 1) * (n - 2) + (n - 1) :=
        Nat.add_le_add_left hvle _
      exact Nat.le_sub_of_add_le h1
    rcases sylvester_consec (n - 1) ((n - 1) * (n - 1) - v.val) hm1 hrem with ⟨a, b, hab⟩
    have hmn : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
    rw [hmn] at hab
    have wloop := ((W_bool_cycle_n hn1 v).repeat_cycle a).append ((W_bool_cycle_n_minus_1 hn v hv).repeat_cycle b)
    rw [← hab] at wloop
    have wAll := w1.append wloop
    have hTot : v.val + ((n - 1) * (n - 1) - v.val) = (n - 1) * (n - 1) :=
      Nat.add_sub_of_le (Nat.le_trans hvle (Nat.le_trans (Nat.le_of_eq (Nat.mul_one (n - 1)).symm) (Nat.mul_le_mul_left (n - 1) hm1)))
    rw [hTot] at wAll; exact wAll
  · -- u != 0: loop at u, then Hamiltonian walk u -> v of length d = (v + n - u) % n <= n - 1
    let d := (v.val + n - u.val) % n
    have hdle : d ≤ n - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hn1)
    have w2 := W_bool_ham_walk hn1 d u
    have hMod2 : (u.val + d) % n = v.val := by
      dsimp [d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hule : u.val ≤ v.val + n := Nat.le_trans (Nat.le_of_lt u.isLt) (Nat.le_add_left n v.val)
      rw [Nat.add_sub_of_le hule, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt v.isLt
    have hFin2 : (⟨(u.val + d) % n, Nat.mod_lt _ hn1⟩ : Fin n) = v := Fin.ext hMod2
    rw [hFin2] at w2
    have hrem : (n - 1) * (n - 2) ≤ (n - 1) * (n - 1) - d := by
      rw [hSq]
      exact Nat.le_sub_of_add_le (Nat.add_le_add_left hdle _)
    rcases sylvester_consec (n - 1) ((n - 1) * (n - 1) - d) hm1 hrem with ⟨a, b, hab⟩
    have hmn : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
    rw [hmn] at hab
    have wloop := ((W_bool_cycle_n hn1 u).repeat_cycle a).append ((W_bool_cycle_n_minus_1 hn u hu).repeat_cycle b)
    rw [← hab] at wloop
    have wAll := wloop.append w2
    have hTot : ((n - 1) * (n - 1) - d) + d = (n - 1) * (n - 1) :=
      Nat.sub_add_cancel (Nat.le_trans hdle (Nat.le_trans (Nat.le_of_eq (Nat.mul_one (n - 1)).symm) (Nat.mul_le_mul_left (n - 1) hm1)))
    rw [hTot] at wAll; exact wAll

/-- Invariant for W_bool walks: every walk u -> v of length l uses q shortcuts (n-1 -> 1)
    satisfying (u + l + q) % n = v and if q >= 1 then l >= (n - 1 - u) + 1 + (q - 1)*(n - 1) + ((v + n - 1) % n).
    Even simpler: track (u + l + q) % n = v AND l + u >= q * (n - 1) + ... Wait:
    Look at the potential phi(x) = if x = 0 then n else x (in {1..n})!
    - On a normal step x -> (x+1)%n:
      * if x = 0 -> 1: delta = 1 - n (drops by n-1)
      * if 1 <= x <= n-2 -> x+1: delta = +1
      * if x = n-1 -> 0: delta = n - (n-1) = +1!
    - On the shortcut n-1 -> 1: delta = 1 - (n-1) = -(n-2)!
    SO ON EVERY STEP:
    - Normal step x != 0: phi increases by +1!
    - Normal step 0 -> 1: phi decreases by (n - 1)!
    - Shortcut n-1 -> 1: phi decreases by (n - 2)!
    Let a = # of (0 -> 1) steps, q = # of (n-1 -> 1) steps!
    Then: phi(v) - phi(u) = (l - a - q) - a*(n - 1) - q*(n - 2) = l - a*n - q*(n - 1)!
    SO: l + phi(u) = phi(v) + a * n + q * (n - 1)!!
    WAIT A SECOND! For u = 0, v = 0: phi(0) = n, so:
    l = a * n + q * (n - 1)!!
    AND since we start at 0, the VERY FIRST step (if l >= 1) MUST be 0 -> 1, so a >= 1!!
    THEREFORE, for any nonempty walk 0 -> 0 of length l in W_bool n:
    l = a * n + q * (n - 1) with a >= 1!!
    SO l - n = (a - 1) * n + q * (n - 1)!!
    For l = (n - 1)^2 = n * (n - 2) + 1:
    l - n = (n - 1)^2 - n = n^2 - 3n + 1 = (n - 1)(n - 2) - 1!
    CAN (n - 1)(n - 2) - 1 = (a - 1) * n + q * (n - 1)?!
    NO! Because mod (n - 1): LHS ≡ -1 ≡ n - 2 (mod n - 1), RHS ≡ a - 1 (mod n - 1),
    so a - 1 >= n - 2, so (a - 1) * n >= (n - 2) * n > (n - 1)(n - 2) - 1!!
    MIND BLOWN!! THAT'S THE SYLVESTER FROBENIUS NUMBER OF (n, n-1)!! -/
def phiW (n : Nat) (x : Fin n) : Nat := if x.val = 0 then n else x.val

theorem W_bool_walk_potential {n : Nat} (hn : 2 ≤ n) :
    ∀ {u v : Fin n} {l : Nat}, BoolWalk (W_bool n) u v l →
      ∃ a q : Nat, l + phiW n u = phiW n v + a * n + q * (n - 1) ∧
                   (u.val = 0 → 1 ≤ l → 1 ≤ a) := by
  intro u v l p
  induction p with
  | nil u =>
    refine ⟨0, 0, by simp, ?_⟩
    intro _ h1; exact absurd h1 (Nat.not_le_of_lt Nat.zero_lt_one)
  | @cons u v' w' l he rest ih =>
    rcases ih with ⟨a, q, hEq, _⟩
    have hEdge : v'.val = (u.val + 1) % n ∨ (u.val = n - 1 ∧ v'.val = 1) := by
      simpa [W_bool] using he
    cases hEdge with
    | inl hNext =>
      by_cases hu0 : u.val = 0
      · -- u = 0 -> v' = 1: phi(u) = n, phi(v') = 1
        have hv1 : v'.val = 1 := by
          rw [hu0, Nat.zero_add] at hNext
          exact hNext.trans (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hn))
        have hpu : phiW n u = n := by simp [phiW, hu0]
        have hpv : phiW n v' = 1 := by simp [phiW, hv1]
        refine ⟨a + 1, q, ?_, fun _ _ => Nat.succ_pos a⟩
        rw [hpu]
        rw [hpv] at hEq
        calc
          l + 1 + n = (l + 1) + n := rfl
          _ = (phiW n w' + a * n + q * (n - 1)) + n := by rw [hEq]
          _ = phiW n w' + (a * n + n) + q * (n - 1) := by rw [Nat.add_right_comm (phiW n w' + a * n) (q * (n - 1)) n, Nat.add_assoc (phiW n w') (a * n) n]
          _ = phiW n w' + (a + 1) * n + q * (n - 1) := by rw [Nat.succ_mul]
      · -- u != 0: either u = n - 1 (so v' = 0, phi(v') = n = u + 1) or u < n - 1 (so v' = u + 1)
        have hpu : phiW n u = u.val := by simp [phiW, hu0]
        have hpv : phiW n v' = u.val + 1 := by
          by_cases huEnd : u.val + 1 = n
          · have hv0 : v'.val = 0 := by rw [hNext, huEnd, Nat.mod_self]
            simp [phiW, hv0, huEnd]
          · have hlt : u.val + 1 < n := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt u.isLt) huEnd
            have hv : v'.val = u.val + 1 := by rw [hNext, Nat.mod_eq_of_lt hlt]
            have hvne : v'.val ≠ 0 := by rw [hv]; exact Nat.succ_ne_zero _
            simp [phiW, hvne, hv]
        refine ⟨a, q, ?_, fun h0 _ => absurd h0 hu0⟩
        rw [hpu]
        rw [hpv] at hEq
        rw [Nat.add_assoc, Nat.add_comm 1 u.val, hEq]
    | inr hShort =>
      -- u = n - 1, v' = 1: phi(u) = n - 1, phi(v') = 1
      rcases hShort with ⟨huEnd, hv1⟩
      have hu0 : u.val ≠ 0 := by rw [huEnd]; exact Nat.ne_of_gt (Nat.le_sub_of_add_le hn)
      have hpu : phiW n u = n - 1 := by simp [phiW, hu0]; exact huEnd
      have hpv : phiW n v' = 1 := by simp [phiW, hv1]
      refine ⟨a, q + 1, ?_, fun h0 _ => absurd h0 hu0⟩
      rw [hpu]
      rw [hpv] at hEq
      calc
        l + 1 + (n - 1) = (phiW n w' + a * n + q * (n - 1)) + (n - 1) := by rw [hEq]
        _ = phiW n w' + a * n + (q * (n - 1) + (n - 1)) := Nat.add_assoc _ _ _
        _ = phiW n w' + a * n + (q + 1) * (n - 1) := by rw [Nat.succ_mul]

theorem W_bool_no_walk_sq {n : Nat} (hn : 2 ≤ n) :
    ¬ BoolWalk (W_bool n) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
                          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
                          ((n - 1) * (n - 1)) := by
  intro hW
  rcases W_bool_walk_potential hn hW with ⟨a, q, hEq, ha1⟩
  have hm1 : 1 ≤ n - 1 := Nat.le_sub_of_add_le hn
  have hpos : 1 ≤ (n - 1) * (n - 1) := Nat.mul_le_mul hm1 hm1
  have ha : 1 ≤ a := ha1 rfl hpos
  have h1 : (n - 1) * (n - 1) = a * n + q * (n - 1) := by
    have hphi : phiW n ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ = n := by simp [phiW]
    rw [hphi] at hEq
    have hEq' : (n - 1) * (n - 1) + n = (a * n + q * (n - 1)) + n := by
      rw [hEq, Nat.add_comm n (a * n), Nat.add_assoc, Nat.add_comm n (q * (n - 1)), ← Nat.add_assoc]
    exact Nat.add_right_cancel hEq'
  -- Take mod (n - 1): 0 = (a * n + q * (n - 1)) % (n - 1) = a % (n - 1)
  have hmn : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hn)).symm
  have hdvd : (n - 1) ∣ a := by
    have h2 : (n - 1) ∣ a * n + q * (n - 1) := by rw [← h1]; exact Nat.dvd_mul_left (n - 1) (n - 1)
    have h3 : a * n + q * (n - 1) = a + (a + q) * (n - 1) := by
      calc a * n + q * (n - 1) = a * ((n - 1) + 1) + q * (n - 1) := by rw [← hmn]
        _ = a * (n - 1) + a + q * (n - 1) := by rw [Nat.mul_succ]
        _ = a * (n - 1) + q * (n - 1) + a := by rw [Nat.add_right_comm]
        _ = (a + q) * (n - 1) + a := by rw [← Nat.add_mul]
        _ = a + (a + q) * (n - 1) := Nat.add_comm _ _
    rw [h3] at h2
    exact (Nat.dvd_add_left (Nat.dvd_mul_left (n - 1) (a + q))).mp h2
  -- Since a >= 1 and (n - 1) | a, we have n - 1 <= a!
  have ha_ge : n - 1 ≤ a := Nat.le_of_dvd ha hdvd
  -- Then a * n >= (n - 1) * n > (n - 1) * (n - 1)!
  have hlt : (n - 1) * (n - 1) < (n - 1) * n :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_one) hm1
  have hge : (n - 1) * n ≤ (n - 1) * (n - 1) := by
    rw [h1]
    exact Nat.le_trans (Nat.mul_le_mul_right n ha_ge) (Nat.le_add_right _ _)
  exact Nat.not_lt_of_ge hge hlt

/-! ### Part 1c: Classical Wielandt Equality Isomorphism (n >= 3) -/

/-- If n >= 3 and g <= n - 2, then (n - g) + (n - 1) * g <= (n - 1)^2. -/
theorem wielandt_gap_of_short_cycle (n g : Nat) (hn : 3 ≤ n) (hg1 : 1 ≤ g) (hg : g ≤ n - 2) :
    (n - g) + (n - 1) * g ≤ (n - 1) * (n - 1) := by
  have hgn : g ≤ n := Nat.le_trans hg (Nat.sub_le n 2)
  have h1 : n - g + (n - 1) * g = n + (n - 2) * g := by
    have hnm : n - 2 + 1 = n - 1 := sub2_add1 hn
    calc n - g + (n - 1) * g = n - g + (n - 2 + 1) * g := by rw [hnm]
      _ = n - g + ((n - 2) * g + g) := by rw [Nat.add_mul, Nat.one_mul]
      _ = n - g + (g + (n - 2) * g) := by rw [Nat.add_comm ((n - 2) * g) g]
      _ = (n - g + g) + (n - 2) * g := (Nat.add_assoc _ _ _).symm
      _ = n + (n - 2) * g := by rw [Nat.sub_add_cancel hgn]
  rw [h1]
  have h2 : n + (n - 2) * g ≤ n + (n - 2) * (n - 2) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left (n - 2) hg) n
  -- Need n + (n - 2)^2 <= (n - 1)^2, i.e., n + m^2 <= (m + 1)^2 = m^2 + 2m + 1 where m = n - 2 >= 1:
  -- since n = m + 2 <= 2m + 1 for m >= 1!
  have hm1 : 1 ≤ n - 2 := Nat.le_sub_of_add_le hn
  have hnm2 : n = (n - 2) + 2 := (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 2) hn)).symm
  have hnm1 : n - 1 = (n - 2) + 1 := (sub2_add1 hn).symm
  refine Nat.le_trans h2 ?_
  have hexp : (n - 2 + 1) * (n - 2 + 1) = (n - 2) * (n - 2) + (n - 2) + (n - 2) + 1 := by
    rw [Nat.mul_succ, Nat.succ_mul, ← Nat.add_assoc]
  calc
    n + (n - 2) * (n - 2) = (n - 2 + 2) + (n - 2) * (n - 2) := congrArg (· + (n - 2) * (n - 2)) hnm2
    _ = (n - 2) * (n - 2) + (n - 2) + 2 := by
      rw [Nat.add_comm (n - 2 + 2) ((n - 2) * (n - 2)), Nat.add_assoc]
    _ ≤ (n - 2) * (n - 2) + (n - 2) + (n - 2 + 1) := Nat.add_le_add_left (Nat.succ_le_succ hm1) _
    _ = (n - 2) * (n - 2) + (n - 2) + (n - 2) + 1 := (Nat.add_assoc _ _ _).symm
    _ = (n - 2 + 1) * (n - 2 + 1) := hexp.symm
    _ = (n - 1) * (n - 1) := by rw [← hnm1]

/-- Wielandt Equality Isomorphism (n >= 3):
    If A is primitive and does not have walks of length (n-1)^2 between all pairs,
    then A is isomorphic to W_bool n via a vertex permutation σ. -/
theorem wielandt_equality_iso {n : Nat} (hn : 3 ≤ n) (A : Fin n → Fin n → Bool)
    (hPrim : IsPrimitive A)
    (hNotSq : ∃ u0 v0 : Fin n, ¬ BoolWalk A u0 v0 ((n - 1) * (n - 1))) :
    ∃ σ : Fin n → Fin n,
      (∀ i j, σ i = σ j → i = j) ∧
      (∀ y, ∃ x, σ x = y) ∧
      (∀ i j, A (σ i) (σ j) = W_bool n i j) := by
  have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_succ 2) hn)
  have hn2 : 2 ≤ n := Nat.le_trans (Nat.le_succ 2) hn
  -- Step 1: No simple cycle of length <= n - 2
  have hNoShort : ∀ c, c ≤ n - 2 → ¬ HasSimpleCycle A c := by
    intro c hc hCyc
    have hc1 : 1 ≤ c := hCyc.1
    rcases hNotSq with ⟨u0, v0, hNo⟩
    exact hNo (wielandt_primitive_upper hPrim hCyc u0 v0 ((n - 1) * (n - 1))
      (wielandt_gap_of_short_cycle n c hn hc1 hc))
  -- Step 2: Primitivity implies aperiodicity for any d >= 2
  have hAperiodic : ∀ d, 2 ≤ d → ¬ (∀ L u, BoolWalk A u u L → d ∣ L) := by
    intro d hd hAll
    rcases hPrim with ⟨M, hM⟩
    let u0 : Fin n := ⟨0, hn1⟩
    have h1 : d ∣ M := hAll M u0 (hM u0 u0 M (Nat.le_refl M))
    have h2 : d ∣ (M + 1) := hAll (M + 1) u0 (hM u0 u0 (M + 1) (Nat.le_succ M))
    have h3 : d ∣ 1 := (Nat.dvd_add_right h1).mp h2
    exact Nat.not_lt_of_ge (Nat.le_of_dvd Nat.zero_lt_one h3) (Nat.lt_of_lt_of_le Nat.one_lt_two hd)
  -- Step 3: A MUST have a simple cycle of length n (Hamiltonian cycle)
  have hHam : HasSimpleCycle A n := by
    apply Classical.byContradiction; intro hNoHam
    apply hAperiodic (n - 1) (Nat.le_sub_of_add_le hn)
    intro L u p
    apply closed_walk_dvd_of_simple_dvd (A := A) (d := n - 1) _ L u p
    intro c hCyc
    have hcle : c ≤ n := by rcases hCyc with ⟨_, seq, hSeqInj, _⟩; exact inj_le_of_fin seq hSeqInj
    have hcne_n : c ≠ n := fun hEq => hNoHam (hEq ▸ hCyc)
    have hclt_n : c < n := Nat.lt_of_le_of_ne hcle hcne_n
    have hc_ge : n - 1 ≤ c := by
      apply Classical.byContradiction; intro hlt
      have hle2 : c ≤ n - 2 := Nat.le_sub_one_of_lt (Nat.lt_of_not_le hlt)
      exact hNoShort c hle2 hCyc
    have hc_eq : c = n - 1 := Nat.le_antisymm (Nat.le_sub_one_of_lt hclt_n) hc_ge
    rw [hc_eq]; exact Nat.dvd_refl (n - 1)
  rcases hHam with ⟨_, τ, hτInj, hτEdge⟩
  have hτSurj := surj_of_inj_fin τ hτInj
  -- Step 4: Every edge τ i -> τ j must have j = (i+1)%n or j = (i+2)%n
  have hOnly12 : ∀ i j : Fin n, A (τ i) (τ j) = true →
      j.val = (i.val + 1) % n ∨ j.val = (i.val + 2) % n := by
    intro i j hAij
    -- Distance along Hamiltonian cycle from j back to i is d = (i + n - j) % n
    let d := (i.val + n - j.val) % n
    -- Cycle j -> ... -> i -> j has length d + 1!
    -- If d + 1 <= n - 2, contradicts hNoShort!
    by_cases hd : d + 1 ≤ n - 2
    · exfalso
      apply hNoShort (d + 1) hd
      refine ⟨Nat.succ_pos d, fun k => τ ⟨(j.val + k.val) % n, Nat.mod_lt _ hn1⟩, ?_, ?_⟩
      · intro k1 k2 hEq
        have hIdx := hτInj _ _ hEq
        have hModEq : (j.val + k1.val) % n = (j.val + k2.val) % n := congrArg Fin.val hIdx
        -- Since k1, k2 < d + 1 <= n - 2 < n, their difference mod n = 0 => k1 = k2
        have hk1n : k1.val < n := Nat.lt_of_lt_of_le k1.isLt (Nat.le_trans hd (Nat.sub_le n 2))
        have hk2n : k2.val < n := Nat.lt_of_lt_of_le k2.isLt (Nat.le_trans hd (Nat.sub_le n 2))
        have hSub : ∀ a b : Nat, a < n → b < n → a ≤ b → (j.val + a) % n = (j.val + b) % n → a = b := by
          intro a b ha hb hab hM
          have hdvd : n ∣ (b - a) := by
            have h1 : (j.val + b) % n = ((j.val + a) + (b - a)) % n := by
              rw [Nat.add_assoc, Nat.add_sub_of_le hab]
            rw [h1] at hM
            have h2 : (b - a) % n = 0 := by
              have := congrArg (fun x => (x + n - (j.val + a) % n) % n) hM
              -- Simpler: use Nat.add_mod
              by_cases hba : b - a = 0
              · rw [hba]; exact Nat.zero_mod n
              · exfalso
                have hlt_ba : b - a < n := Nat.lt_of_le_of_lt (Nat.sub_le b a) hb
                -- (j+a) % n + (b-a) is either < n or in [n, 2n-1]
                let r := (j.val + a) % n
                have hr : r < n := Nat.mod_lt _ hn1
                have hM' : r = (r + (b - a)) % n := by
                  rw [mod_add_mod_left]; exact hM
                by_cases hsum : r + (b - a) < n
                · rw [Nat.mod_eq_of_lt hsum] at hM'
                  have : b - a = 0 := by
                    have := congrArg (· - r) hM'
                    rw [Nat.sub_self, Nat.add_sub_cancel_left] at this; exact this.symm
                  exact hba this
                · have hge : n ≤ r + (b - a) := Nat.le_of_not_lt hsum
                  have hlt2 : r + (b - a) - n < n := by
                    have : r + (b - a) < n + n := Nat.add_lt_add hr hlt_ba
                    exact Nat.sub_lt_left_of_lt_add hge this
                  have hMod2 : (r + (b - a)) % n = r + (b - a) - n := by
                    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
                  rw [hMod2] at hM'
                  -- r = r + (b - a) - n => r + n = r + (b - a) => n = b - a, contradicts b - a < n!
                  have hEqN : r + n = r + (b - a) := by
                    have := congrArg (· + n) hM'
                    rwa [Nat.sub_add_cancel hge] at this
                  have : n = b - a := Nat.add_left_cancel hEqN
                  exact Nat.ne_of_lt hlt_ba this.symm
            exact Nat.dvd_of_mod_eq_zero h2
          cases Nat.eq_zero_or_pos (b - a) with
          | inl h0 => exact Nat.le_antisymm hab (Nat.le_of_sub_eq_zero h0)
          | inr hpos => exact absurd (Nat.le_of_dvd hpos hdvd) (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.sub_le b a) hb))
        cases Nat.le_total k1.val k2.val with
        | inl hle => exact Fin.ext (hSub k1.val k2.val hk1n hk2n hle hModEq)
        | inr hle => exact Fin.ext (hSub k2.val k1.val hk2n hk1n hle hModEq.symm).symm
      · intro k
        by_cases hEnd : k.val + 1 = d + 1
        · have hMod0 : (k.val + 1) % (d + 1) = 0 := by rw [hEnd, Nat.mod_self]
          have hkj : (j.val + k.val) % n = i.val := by
            have hk : k.val = d := Nat.succ_inj.mp hEnd
            rw [hk]; dsimp [d]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hjle : j.val ≤ i.val + n := Nat.le_trans (Nat.le_of_lt j.isLt) (Nat.le_add_left n i.val)
            rw [Nat.add_sub_of_le hjle, Nat.add_mod_right]; exact Nat.mod_eq_of_lt i.isLt
          have h0j : (j.val + (k.val + 1) % (d + 1)) % n = j.val := by
            rw [hMod0, Nat.add_zero]; exact Nat.mod_eq_of_lt j.isLt
          have hF1 : (⟨(j.val + k.val) % n, Nat.mod_lt _ hn1⟩ : Fin n) = i := Fin.ext hkj
          have hF2 : (⟨(j.val + (k.val + 1) % (d + 1)) % n, Nat.mod_lt _ hn1⟩ : Fin n) = j := Fin.ext h0j
          dsimp only; rw [hF1, hF2]; exact hAij
        · have hklt : k.val + 1 < d + 1 := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt k.isLt) hEnd
          have hMod : (k.val + 1) % (d + 1) = k.val + 1 := Nat.mod_eq_of_lt hklt
          have hStep := hτEdge ⟨(j.val + k.val) % n, Nat.mod_lt _ hn1⟩
          have hEqMod : ((j.val + k.val) % n + 1) % n = (j.val + (k.val + 1) % (d + 1)) % n := by
            rw [hMod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          have hF : (⟨((j.val + k.val) % n + 1) % n, Nat.mod_lt _ hn1⟩ : Fin n) =
                    ⟨(j.val + (k.val + 1) % (d + 1)) % n, Nat.mod_lt _ hn1⟩ := Fin.ext hEqMod
          rw [hF] at hStep; exact hStep
    · -- d + 1 > n - 2 => d >= n - 2, and d < n => d = n - 2 or d = n - 1!
      have hdlt : d < n := Nat.mod_lt _ hn1
      have hdge : n - 2 ≤ d := by
        have : n - 2 < d + 1 := Nat.lt_of_not_le hd
        exact Nat.le_of_lt_succ this
      have hdCases : d = n - 1 ∨ d = n - 2 := by
        cases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hdlt) with
        | inr h => exact Or.inl h
        | inl hlt =>
          have hle2 : d ≤ n - 2 := Nat.le_sub_one_of_lt hlt
          exact Or.inr (Nat.le_antisymm hle2 hdge)
      -- Recall (j + d) % n = i!
      have hjd : (j.val + d) % n = i.val := by
        dsimp [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hjle : j.val ≤ i.val + n := Nat.le_trans (Nat.le_of_lt j.isLt) (Nat.le_add_left n i.val)
        rw [Nat.add_sub_of_le hjle, Nat.add_mod_right]; exact Nat.mod_eq_of_lt i.isLt
      cases hdCases with
      | inl hd1 =>
        left
        have : (i.val + 1) % n = (j.val + n) % n := by
          rw [← hjd, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, hd1, Nat.sub_add_cancel hn1]
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      | inr hd2 =>
        right
        have : (i.val + 2) % n = (j.val + n) % n := by
          rw [← hjd, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, hd2, Nat.sub_add_cancel hn2]
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  -- Step 5: There must exist at least one skip-1 chord i0 -> (i0 + 2) % n
  have hExChord : ∃ i0 : Fin n, A (τ i0) (τ ⟨(i0.val + 2) % n, Nat.mod_lt _ hn1⟩) = true := by
    apply Classical.byContradiction; intro hNoChord
    -- If no skip-1 chord, every edge is τ i -> τ ((i+1)%n), so every closed walk has length divisible by n!
    apply hAperiodic n hn2
    intro L u p
    rcases hτSurj u with ⟨i0, hi0⟩
    rw [← hi0] at p
    -- Prove by induction on walk: BoolWalk A (τ i) (τ j) L → (i + L) % n = j
    have hMod : ∀ {a b : Fin n} {l : Nat}, BoolWalk A (τ a) (τ b) l → (a.val + l) % n = b.val := by
      intro a b l w
      -- Use general induction on BoolWalk by quantifying a, b
      suffices hGen : ∀ {x y : Fin n} {l : Nat}, BoolWalk A x y l →
          ∀ a b, τ a = x → τ b = y → (a.val + l) % n = b.val by
        exact hGen w a b rfl rfl
      intro x y l w
      induction w with
      | nil _ =>
        intro a b ha hb
        have hab : a = b := hτInj a b (ha.trans hb.symm)
        rw [hab, Nat.add_zero]; exact Nat.mod_eq_of_lt b.isLt
      | @cons x1 y1 z1 l' he _ ih =>
        intro a b ha hb
        rcases hτSurj y1 with ⟨c, hc⟩
        have hAac : A (τ a) (τ c) = true := by rw [ha, hc]; exact he
        have hcVal : c.val = (a.val + 1) % n := by
          cases hOnly12 a c hAac with
          | inl h1 => exact h1
          | inr h2 =>
            have hF : (⟨(a.val + 2) % n, Nat.mod_lt _ hn1⟩ : Fin n) = c := Fin.ext h2.symm
            exact absurd ⟨a, hF.symm ▸ hAac⟩ hNoChord
        have hRest := ih c b hc hb
        rw [← hRest, hcVal, mod_add_mod_left, Nat.add_assoc, Nat.add_comm 1 l']
    have hEq := hMod p
    have hL0 : L % n = 0 := by
      by_cases hLn : L % n = 0
      · exact hLn
      · exfalso
        have hlt : L % n < n := Nat.mod_lt L hn1
        have hM' : (i0.val + L % n) % n = i0.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hEq
        by_cases hsum : i0.val + L % n < n
        · rw [Nat.mod_eq_of_lt hsum] at hM'
          have : L % n = 0 := by
            have := congrArg (· - i0.val) hM'
            rw [Nat.add_sub_cancel_left, Nat.sub_self] at this; exact this
          exact hLn this
        · have hge : n ≤ i0.val + L % n := Nat.le_of_not_lt hsum
          have hlt2 : i0.val + L % n - n < n :=
            Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add i0.isLt hlt)
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hM'
          have hEqN : i0.val + L % n = i0.val + n := by
            have := congrArg (· + n) hM'
            rwa [Nat.sub_add_cancel hge] at this
          exact Nat.ne_of_lt hlt (Nat.add_left_cancel hEqN)
    exact Nat.dvd_of_mod_eq_zero hL0
  -- Step 6: Rotate τ so that i0 becomes n - 1!
  rcases hExChord with ⟨i0, hi0Edge⟩
  let σ : Fin n → Fin n := fun k => τ ⟨(i0.val + 1 + k.val) % n, Nat.mod_lt _ hn1⟩
  have hσInj : ∀ a b, σ a = σ b → a = b := by
    intro a b hEq
    have hIdx := congrArg Fin.val (hτInj _ _ hEq)
    have hSub : ∀ x y : Fin n, x.val ≤ y.val →
        (i0.val + 1 + x.val) % n = (i0.val + 1 + y.val) % n → x = y := by
      intro x y hxy hM
      let r := (i0.val + 1 + x.val) % n
      have hr : r < n := Nat.mod_lt _ hn1
      have hM' : r = (r + (y.val - x.val)) % n := by
        have h1 : i0.val + 1 + y.val = (i0.val + 1 + x.val) + (y.val - x.val) := by
          rw [Nat.add_assoc (i0.val + 1), Nat.add_sub_of_le hxy]
        rw [mod_add_mod_left, ← h1]; exact hM
      by_cases hyx : y.val - x.val = 0
      · exact Fin.ext (Nat.le_antisymm hxy (Nat.le_of_sub_eq_zero hyx))
      · exfalso
        have hlt : y.val - x.val < n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) y.isLt
        by_cases hsum : r + (y.val - x.val) < n
        · rw [Nat.mod_eq_of_lt hsum] at hM'
          have := congrArg (· - r) hM'
          rw [Nat.sub_self, Nat.add_sub_cancel_left] at this; exact hyx this.symm
        · have hge : n ≤ r + (y.val - x.val) := Nat.le_of_not_lt hsum
          have hlt2 : r + (y.val - x.val) - n < n :=
            Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add hr hlt)
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hM'
          have hEqN : r + n = r + (y.val - x.val) := by
            have := congrArg (· + n) hM'
            rwa [Nat.sub_add_cancel hge] at this
          exact Nat.ne_of_lt hlt (Nat.add_left_cancel hEqN).symm
    cases Nat.le_total a.val b.val with
    | inl hle => exact hSub a b hle hIdx
    | inr hle => exact (hSub b a hle hIdx.symm).symm
  have hσSurj := surj_of_inj_fin σ hσInj
  -- Every W_bool edge is in A(σ _, σ _)
  have hW_sub_A : ∀ i j, W_bool n i j = true → A (σ i) (σ j) = true := by
    intro i j hW
    have hCases : j.val = (i.val + 1) % n ∨ (i.val = n - 1 ∧ j.val = 1) := by
      simpa [W_bool] using hW
    cases hCases with
    | inl hNext =>
      have hStep := hτEdge ⟨(i0.val + 1 + i.val) % n, Nat.mod_lt _ hn1⟩
      have hMod : ((i0.val + 1 + i.val) % n + 1) % n = (i0.val + 1 + j.val) % n := by
        rw [hNext, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_mod (i0.val + 1), Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_assoc]
      have hF : (⟨((i0.val + 1 + i.val) % n + 1) % n, Nat.mod_lt _ hn1⟩ : Fin n) =
                ⟨(i0.val + 1 + j.val) % n, Nat.mod_lt _ hn1⟩ := Fin.ext hMod
      rw [hF] at hStep; exact hStep
    | inr hShort =>
      rcases hShort with ⟨hi, hj⟩
      have hMod1 : (i0.val + 1 + i.val) % n = i0.val := by
        rw [hi, Nat.add_assoc, Nat.add_comm 1 (n - 1), Nat.sub_add_cancel hn1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt i0.isLt
      have hF1 : (⟨(i0.val + 1 + i.val) % n, Nat.mod_lt _ hn1⟩ : Fin n) = i0 := Fin.ext hMod1
      have hF2 : (⟨(i0.val + 1 + j.val) % n, Nat.mod_lt _ hn1⟩ : Fin n) =
                 ⟨(i0.val + 2) % n, Nat.mod_lt _ hn1⟩ := Fin.ext (by rw [hj, Nat.add_assoc])
      dsimp only [σ]; rw [hF1, hF2]; exact hi0Edge
  -- Lift BoolWalk from W_bool to A via σ
  have hLift : ∀ {a b : Fin n} {l : Nat}, BoolWalk (W_bool n) a b l → BoolWalk A (σ a) (σ b) l := by
    intro a b l w
    induction w with
    | nil _ => exact BoolWalk.nil _
    | cons he _ ih => exact BoolWalk.cons (hW_sub_A _ _ he) ih
  -- Step 7: No extra edge in A(σ _, σ _)!
  refine ⟨σ, hσInj, hσSurj, ?_⟩
  intro i j
  cases hW : W_bool n i j
  · -- W_bool n i j = false: show A (σ i) (σ j) = false
    cases hA : A (σ i) (σ j)
    · rfl
    · exfalso
      -- By hOnly12 on τ, j must be (i+1)%n or (i+2)%n
      have h12 := hOnly12 ⟨(i0.val + 1 + i.val) % n, Nat.mod_lt _ hn1⟩
                          ⟨(i0.val + 1 + j.val) % n, Nat.mod_lt _ hn1⟩ hA
      have hStep1 : j.val = (i.val + 1) % n ∨ j.val = (i.val + 2) % n := by
        cases h12 with
        | inl h1 =>
          left
          have hEq : (i0.val + 1 + j.val) % n = (i0.val + 1 + ((i.val + 1) % n)) % n := by
            have h1' : (i0.val + 1 + j.val) % n = ((i0.val + 1 + i.val) % n + 1) % n := h1
            rw [h1', mod_add_mod_left, mod_add_mod_right, Nat.add_assoc]
          have hσEq : σ j = σ ⟨(i.val + 1) % n, Nat.mod_lt _ hn1⟩ := by dsimp [σ]; congr 1; exact Fin.ext hEq
          exact congrArg Fin.val (hσInj _ _ hσEq)
        | inr h2 =>
          right
          have hEq : (i0.val + 1 + j.val) % n = (i0.val + 1 + ((i.val + 2) % n)) % n := by
            have h2' : (i0.val + 1 + j.val) % n = ((i0.val + 1 + i.val) % n + 2) % n := h2
            rw [h2', mod_add_mod_left, mod_add_mod_right, Nat.add_assoc]
          have hσEq : σ j = σ ⟨(i.val + 2) % n, Nat.mod_lt _ hn1⟩ := by dsimp [σ]; congr 1; exact Fin.ext hEq
          exact congrArg Fin.val (hσInj _ _ hσEq)
      cases hStep1 with
      | inl hNext =>
        have : W_bool n i j = true := by simp [W_bool, hNext]
        rw [hW] at this; exact absurd this (by decide)
      | inr hSkip =>
        -- So j = (i + 2) % n and i != n - 1 (since if i = n - 1 then j = 1 => W_bool = true)
        have hi_ne : i.val ≠ n - 1 := by
          intro hiEnd
          have hj1 : j.val = 1 := by
            rw [hSkip, hiEnd]
            have : (n - 1) + 2 = n + 1 := by
              calc (n - 1) + 2 = ((n - 1) + 1) + 1 := rfl
                _ = n + 1 := congrArg (· + 1) (Nat.sub_add_cancel hn1)
            rw [this, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hn2)
          have : W_bool n i j = true := by simp [W_bool, hiEnd, hj1]
          rw [hW] at this; exact absurd this (by decide)
        -- Construct an (n - 1)-cycle from 0 to 0 in A using 0 -> ... -> i -> j -> ... -> 0!
        -- Length: i.val + 1 + (n - 2 - i.val) = n - 1!
        have hi_le : i.val ≤ n - 2 := Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt i.isLt) hi_ne)
        let z0 : Fin n := ⟨0, hn1⟩
        have w1 : BoolWalk A (σ z0) (σ i) i.val := by
          have w := W_bool_ham_walk hn1 i.val z0
          have hF : (⟨(z0.val + i.val) % n, Nat.mod_lt _ hn1⟩ : Fin n) = i :=
            Fin.ext (by simp [z0]; exact Nat.mod_eq_of_lt i.isLt)
          rw [hF] at w; exact hLift w
        have w2 : BoolWalk A (σ j) (σ z0) (n - 2 - i.val) := by
          have w := W_bool_ham_walk hn1 (n - 2 - i.val) j
          have hMod0 : (j.val + (n - 2 - i.val)) % n = 0 := by
            rw [hSkip, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 2 _, ← Nat.add_assoc,
                Nat.add_sub_of_le hi_le, Nat.sub_add_cancel hn2, Nat.mod_self]
          have hF : (⟨(j.val + (n - 2 - i.val)) % n, Nat.mod_lt _ hn1⟩ : Fin n) = z0 := Fin.ext hMod0
          rw [hF] at w; exact hLift w
        have wCyc0 : BoolWalk A (σ z0) (σ z0) (n - 1) := by
          have w := w1.append (BoolWalk.cons hA w2)
          have hLen : i.val + ((n - 2 - i.val) + 1) = n - 1 := by
            rw [← Nat.add_assoc, Nat.add_sub_of_le hi_le]
            exact sub2_add1 hn
          rw [hLen] at w; exact w
        -- Repeat wCyc0 (n - 1) times => BoolWalk A (σ 0) (σ 0) ((n-1)^2)!
        have w00 : BoolWalk A (σ z0) (σ z0) ((n - 1) * (n - 1)) := wCyc0.repeat_cycle (n - 1)
        -- Now EVERY pair (u0, v0) has a walk of length (n-1)^2 in A: contradiction with hNotSq!
        rcases hNotSq with ⟨u0, v0, hNo⟩
        rcases hσSurj u0 with ⟨a, ha⟩
        rcases hσSurj v0 with ⟨b, hb⟩
        rw [← ha, ← hb] at hNo
        by_cases h00 : a.val = 0 ∧ b.val = 0
        · have ha0 : a = z0 := Fin.ext h00.1
          have hb0 : b = z0 := Fin.ext h00.2
          rw [ha0, hb0] at hNo; exact hNo w00
        · exact hNo (hLift (W_bool_walk_sq_of_ne_0_0 hn2 a b h00))
  · exact hW_sub_A i j hW

#print axioms wielandt_primitive_upper
#print axioms W_bool_no_walk_sq
#print axioms W_bool_walk_sq_of_ne_0_0
#print axioms wielandt_equality_iso

end WielandtEquality
