import Target
import Mathlib.Tactic

open Finset

theorem ramsey_weight_eq {N : ℕ} (p : Fin N → ℝ) (V : Fin N → Prop) [DecidablePred V] :
    ramseyWeightOf p V = ∑ z, if V z then p z else 0 := by
  classical
  rw [ramseyWeightOf, Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ => by congr

theorem ramsey_two_two : ramseyLemmaTwoTwo := by
  classical
  intro N T hT L hL p hp hcap x y hxy hscore
  have hp0 : ∀ z, 0 ≤ p z := fun z => (hp.1 z).1
  have key : ∀ V : Fin N → Prop, ramseyWeightOf p V = ∑ z, if V z then p z else 0 := by
    intro V
    rw [ramseyWeightOf, Finset.sum_filter]
  have hin : ∀ w, ∑ z, (if T z w then p z else 0) =
      ∑ z, p z - ∑ z, (if T w z then p z else 0) - p w := by
    intro w
    have e : ∀ z, (if T z w then p z else 0) =
        p z - (if T w z then p z else 0) - (if z = w then p z else 0) := by
      intro z
      by_cases hzw : z = w
      · subst hzw
        simp [hT.1 z]
      · have h := hT.2 z w hzw
        by_cases h1 : T z w <;> by_cases h2 : T w z <;> simp_all
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp
  have hdist : ramseyDistance T p x y = 2 * ramseyWeightOf p (fun z => T x z ∧ T z y) +
      2 * (if T x y then p y else 0) + (∑ z, (if T y z then p z else 0) -
        ∑ z, (if T x z then p z else 0)) := by
    have d1 : ramseyDistance T p x y =
        ∑ z, (if (T x z ∧ ¬ T y z) ∨ (T y z ∧ ¬ T x z) then p z else 0) := by
      rw [ramseyDistance, key]
      exact Finset.sum_congr rfl fun z _ => by congr
    have d2 : ramseyWeightOf p (fun z => T x z ∧ T z y) =
        ∑ z, (if T x z ∧ T z y then p z else 0) := by
      rw [key]
      exact Finset.sum_congr rfl fun z _ => by congr
    rw [d1, d2]
    have e : ∀ z, (if (T x z ∧ ¬ T y z) ∨ (T y z ∧ ¬ T x z) then p z else 0) =
        2 * (if T x z ∧ T z y then p z else 0) + 2 * (if z = y then (if T x y then p y else 0) else 0) +
          ((if T y z then p z else 0) - (if T x z then p z else 0)) := by
      intro z
      by_cases hzy : z = y
      · subst hzy
        have h := hT.1 z
        by_cases h1 : T x z <;> simp [h, h1]
        ring
      · have h := hT.2 z y hzy
        by_cases h1 : T z y <;> by_cases h2 : T y z <;> by_cases h3 : T x z <;> simp_all
        all_goals ring
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  have hs : ∀ w, ramseyScore T p w = 2 * ∑ z, (if T w z then p z else 0) - 1 + p w := by
    intro w
    rw [ramseyScore, key, key, hin, hp.2]
    ring
  rw [hs, hs] at hscore
  have hpy : (if T x y then p y else 0) ≤ p y := by
    split_ifs
    · exact le_rfl
    · exact hp0 y
  have h1 := hcap x
  have h2 := hcap y
  have e3 : 2 / L = 2 * (1 / L) := by ring
  rw [hdist, e3]
  linarith

theorem ramsey_greedy {ι : Type*} [DecidableEq ι] (s : ι → ℕ) (R : ι → ι → Prop)
    (hsymm : ∀ a b, R a b → R b a) (hrefl : ∀ a, R a a) (X : Finset ι) :
    ∃ K ⊆ X, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ R a b) ∧
      ∀ k ∈ X, ∃ l ∈ K, s k ≤ s l ∧ R k l := by
  refine Finset.induction_on_min_value s X ⟨∅, Finset.Subset.refl _, by simp, by simp⟩ ?_
  · intro a X _ hmin ih
    obtain ⟨K, hKX, hK, hcov⟩ := ih
    by_cases h : ∃ l ∈ K, R a l
    · obtain ⟨l, hl, hal⟩ := h
      refine ⟨K, hKX.trans (Finset.subset_insert _ _), hK, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact ⟨l, hl, hmin l (hKX hl), hal⟩
      · exact hcov k hk
    · refine ⟨insert a K, Finset.insert_subset_insert a hKX, ?_, fun k hk => ?_⟩
      · intro b hb c hc hbc hR
        rcases Finset.mem_insert.1 hb with rfl | hb' <;> rcases Finset.mem_insert.1 hc with rfl | hc'
        · exact hbc rfl
        · exact h ⟨c, hc', hR⟩
        · exact h ⟨b, hb', hsymm _ _ hR⟩
        · exact hK b hb' c hc' hbc hR
      · rcases Finset.mem_insert.1 hk with rfl | hk
        · exact ⟨k, Finset.mem_insert_self _ _, le_rfl, hrefl k⟩
        · obtain ⟨l, hl, h1⟩ := hcov k hk
          exact ⟨l, Finset.mem_insert_of_mem hl, h1⟩

theorem ramsey_weight_mono {N : ℕ} {p : Fin N → ℝ} (hp : ∀ z, 0 ≤ p z) {V W : Fin N → Prop}
    (h : ∀ z, V z → W z) : ramseyWeightOf p V ≤ ramseyWeightOf p W := by
  classical
  rw [ramseyWeightOf, ramseyWeightOf]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hp z
  rw [Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, h z hz.2⟩

theorem ramsey_weight_nonneg {N : ℕ} {p : Fin N → ℝ} (hp : ∀ z, 0 ≤ p z) (V : Fin N → Prop) :
    0 ≤ ramseyWeightOf p V := by
  classical
  rw [ramseyWeightOf]
  exact Finset.sum_nonneg fun z _ => hp z

theorem ramsey_dist_self {N : ℕ} (T : Fin N → Fin N → Prop) (p : Fin N → ℝ) (x : Fin N) :
    ramseyDistance T p x x = 0 := by
  classical
  rw [ramseyDistance, ramsey_weight_eq]
  simp

theorem ramsey_dist_comm {N : ℕ} (T : Fin N → Fin N → Prop) (p : Fin N → ℝ) (x y : Fin N) :
    ramseyDistance T p x y = ramseyDistance T p y x := by
  rw [ramseyDistance, ramseyDistance]
  congr 1
  funext z
  exact propext or_comm

theorem ramsey_dist_triangle {N : ℕ} (T : Fin N → Fin N → Prop) {p : Fin N → ℝ}
    (hp : ∀ z, 0 ≤ p z) (x y w : Fin N) :
    ramseyDistance T p x y ≤ ramseyDistance T p x w + ramseyDistance T p w y := by
  classical
  rw [ramseyDistance, ramseyDistance, ramseyDistance, ramsey_weight_eq, ramsey_weight_eq,
    ramsey_weight_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have := hp z
  by_cases h1 : T x z <;> by_cases h2 : T y z <;> by_cases h3 : T w z <;> simp [h1, h2, h3, this]

theorem ramsey_mem_ball {N : ℕ} {T : Fin N → Fin N → Prop} {p : Fin N → ℝ} {y x : Fin N}
    {r : ℝ} : x ∈ ramseyBall T p y r ↔ ramseyDistance T p x y ≤ r := by
  classical
  rw [ramseyBall]
  simp

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n m N T hT src dst harc i S C p hC hp r L hS hcap hscat hscore
  have hp0 : ∀ z, 0 ≤ p z := fun z => (hp.1 z).1
  have hL0 : 0 < L := by
    have : (0 : ℝ) < ((42 * r + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    exact mul_pos (by norm_num) this
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ramseyCandidateSlots src dst C i := ⟨_, rfl⟩
  have hYm : ∀ a, a ∈ Y ↔ src a.1 = i ∧ a.2 ∈ C (dst a.1) := fun a => by
    rw [hY]
    simp [ramseyCandidateSlots]
  have hYc : Y.card ≤ r * 2 := by
    refine (Finset.card_le_card (t := (Finset.univ.filter fun a => src a = i).biUnion
      fun a => (C (dst a)).image (Prod.mk a)) fun a ha => ?_).trans
        (Finset.card_biUnion_le_card_mul _ _ 2 fun a ha => ?_)
    · have h := (hYm a).1 ha
      exact Finset.mem_biUnion.2 ⟨a.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩,
        Finset.mem_image.2 ⟨a.2, h.2, rfl⟩⟩
    · have h := (Finset.mem_filter.1 ha).2
      exact Finset.card_image_le.trans (hC _ (h ▸ harc a)).1.le
  rw [← hY]
  obtain ⟨X, hX⟩ : ∃ X, X = ramseyBadCandidates T p L Y S := ⟨_, rfl⟩
  rw [← hX]
  have hXm : ∀ x ∈ X, x ∈ S ∧ ∃ F ⊆ Y,
      L / 4 * ramseyWeightOf p (fun z => ∃ a ∈ F, T x z ∧ T z a.2) < (F.card : ℝ) := by
    intro x hx
    rw [hX, ramseyBadCandidates, Finset.mem_filter] at hx
    refine ⟨hx.1, ?_⟩
    have h := hx.2
    rw [ramseyCandidateGood] at h
    push Not at h
    exact h
  clear_value L r
  choose! F hF using fun x hx => (hXm x hx).2
  obtain ⟨t, ht⟩ : ∃ t : Fin N → ℕ, ∀ x, t x = 8 * (F x).card + 2 := ⟨_, fun _ => rfl⟩
  have hs1 : ∀ x ∈ X, 1 ≤ (F x).card := by
    intro x hx
    have h := (mul_nonneg (by positivity : 0 ≤ L / 4) (ramsey_weight_nonneg hp0 _)).trans_lt
      (hF x hx).2
    exact_mod_cast h
  have hmem : ∀ x ∈ X, ∀ a ∈ F x, a.2 ∈ ramseyBall T p x ((t x : ℝ) / L) := by
    intro x hx a ha
    obtain ⟨hsub, hlt⟩ := hF x hx
    have haY := (hYm a).1 (hsub ha)
    have hij : i < dst a.1 := haY.1 ▸ harc a.1
    have hxS := (hXm x hx).1
    have hne : x ≠ a.2 := fun h => Finset.disjoint_left.1 (hC _ hij).2 hxS (h ▸ haY.2)
    have h1 := ramsey_two_two N T hT L hL0 p hp hcap x a.2 hne (hscore _ hij x hxS a.2 haY.2)
    have h2 : ramseyWeightOf p (fun z => T x z ∧ T z a.2) ≤
        ramseyWeightOf p (fun z => ∃ a ∈ F x, T x z ∧ T z a.2) :=
      ramsey_weight_mono hp0 fun z hz => ⟨a, ha, hz⟩
    have h3 : 2 / L * L = 2 := div_mul_cancel₀ _ hL0.ne'
    have h4 := mul_le_mul_of_nonneg_right (h1.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left h2 zero_le_two) (2 / L))) hL0.le
    rw [add_mul, h3] at h4
    rw [ramsey_mem_ball, ramsey_dist_comm, le_div_iff₀ hL0, ht]
    push_cast
    linarith
  have hself : ∀ x, x ∈ ramseyBall T p x ((t x : ℝ) / L) := fun x => by
    rw [ramsey_mem_ball, ramsey_dist_self]
    positivity
  obtain ⟨K, hKX, hK, hcov⟩ := ramsey_greedy (fun x => (F x).card)
    (fun x y => ∃ w, w ∈ ramseyBall T p x ((t x : ℝ) / L) ∧ w ∈ ramseyBall T p y ((t y : ℝ) / L))
    (fun _ _ ⟨w, h1, h2⟩ => ⟨w, h2, h1⟩) (fun x => ⟨x, hself x, hself x⟩) X
  have hsub : X ⊆ K.biUnion fun y => S ∩ ramseyBall T p y (((2 * t y : ℕ) : ℝ) / L) := by
    intro x hx
    obtain ⟨y, hy, hxy, w, hw1, hw2⟩ := hcov x hx
    refine Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_inter.2 ⟨(hXm x hx).1, ?_⟩⟩
    rw [ramsey_mem_ball] at hw1 hw2 ⊢
    have t1 := ramsey_dist_triangle T hp0 x y w
    rw [ramsey_dist_comm T p x w] at t1
    have h1 : (t x : ℝ) ≤ t y := by
      rw [ht, ht]
      exact_mod_cast (by omega : 8 * (F x).card + 2 ≤ 8 * (F y).card + 2)
    have h2 : (t x : ℝ) / L ≤ t y / L := div_le_div_of_nonneg_right h1 hL0.le
    have e : ((2 * t y : ℕ) : ℝ) / L = t y / L + t y / L := by
      push_cast
      ring
    rw [e]
    linarith
  have hdis : ∑ y ∈ K, (F y).card ≤ Y.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.2 fun y hy => (hF y (hKX hy)).1)
    · intro x hx y hy hxy
      refine Finset.disjoint_left.2 fun a ha hb => ?_
      exact hK x hx y hy hxy ⟨a.2, hmem x (hKX hx) a ha, hmem y (hKX hy) a hb⟩
  calc X.card ≤ ∑ y ∈ K, (S ∩ ramseyBall T p y (((2 * t y : ℕ) : ℝ) / L)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ y ∈ K, 21 * (F y).card := by
        refine Finset.sum_le_sum fun y hy => (hscat y (2 * t y)).trans ?_
        have := hs1 y (hKX hy)
        rw [ht]
        omega
    _ = 21 * ∑ y ∈ K, (F y).card := (Finset.mul_sum _ _ _).symm
    _ ≤ 42 * r := by omega
