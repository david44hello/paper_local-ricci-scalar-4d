-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LocalRicciScalar4D.Core
import Mathlib.Data.Nat.Find
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Appendix B, Lemma B.1(3) & Proposition B.2: Volume-Packing Compactness & Collar Barrier

Pure-Mathlib unconditional proof of:
1. Local compactness from assumed uniform `ε`-separated packing bounds in a complete metric space,
2. Finiteness of subsets with no accumulation point anywhere in a compact set `K`,
3. Finite-set annulus gap selection in `(r₁, r₂)`, and
4. Continuous-time Intermediate Value Theorem collar barrier preventing interior escape and
   exterior penetration (does not construct the collar; `prop_B2_volume_packing_compactness_and_collar_barrier`).
-/

public section

namespace LocalRicciScalar4D

private theorem isCompact_of_packing_bound {X : Type*} [MetricSpace X] [CompleteSpace X]
    (K : Set X) (hK : IsClosed K)
    (hpack : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s : Finset X,
      (s : Set X) ⊆ K → (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ dist x y) → s.card ≤ N) :
    IsCompact K := by
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨?_, hK.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hpack ε hε
  classical
  let P : ℕ → Prop := fun n => ∃ s : Finset X,
    (s : Set X) ⊆ K ∧ (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ dist x y) ∧ s.card = n
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  let m : ℕ := Nat.findGreatest P N
  have hPm : P m := Nat.findGreatest_spec (Nat.zero_le N) hP0
  obtain ⟨s, hsK, hs_sep, hs_card⟩ := hPm
  refine ⟨(s : Set X), s.finite_toSet, ?_⟩
  intro z hzK
  rw [Set.mem_iUnion₂]
  by_contra hfar
  push Not at hfar
  have hz_notin : z ∉ s := fun hzs => by
    have hlt := hfar z hzs
    rw [Metric.mem_ball, dist_self] at hlt
    exact hlt hε
  let s' : Finset X := insert z s
  have hs'K : (s' : Set X) ⊆ K := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hws
    · exact hzK
    · exact hsK hws
  have hs'_sep : ∀ x ∈ s', ∀ y ∈ s', x ≠ y → ε ≤ dist x y := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxs <;>
    rcases Finset.mem_insert.mp hy with rfl | hys
    · exact absurd rfl hxy
    · have hnb := hfar y hys
      rw [Metric.mem_ball] at hnb
      exact not_lt.mp hnb
    · have hnb := hfar x hxs
      rw [Metric.mem_ball, dist_comm] at hnb
      exact not_lt.mp hnb
    · exact hs_sep x hxs y hys hxy
  have hcard' : s'.card = m + 1 := by
    rw [Finset.card_insert_of_notMem hz_notin, hs_card]
  have hleN : m + 1 ≤ N := hcard' ▸ hN s' hs'K hs'_sep
  have hPm1 : P (m + 1) := ⟨s', hs'K, hs'_sep, hcard'⟩
  have hle_m : m + 1 ≤ m := Nat.le_findGreatest hleN hPm1
  omega

private theorem discrete_in_compact_finite {X : Type*} [MetricSpace X] (K S : Set X)
    (hK : IsCompact K)
    (hdisc : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∩ S ⊆ {x}) :
    (S ∩ K).Finite := by
  classical
  choose U hU_open hU_mem hU_sub using hdisc
  have hcov : K ⊆ ⋃ (x : K), U x.1 x.2 := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hU_mem x hx⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => U x.1 x.2) (fun x => hU_open x.1 x.2) hcov
  refine (t.image Subtype.val).finite_toSet.subset ?_
  intro y ⟨hyS, hyK⟩
  have hy_cov := ht hyK
  rw [Set.mem_iUnion₂] at hy_cov
  obtain ⟨x, hxt, hyUx⟩ := hy_cov
  have hy_eq : y = x.1 := Set.mem_singleton_iff.mp (hU_sub x.1 x.2 ⟨hyUx, hyS⟩)
  rw [hy_eq]
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hxt, rfl⟩)

private theorem regular_annulus_gap (r₁ r₂ : ℝ) (F : Finset ℝ) (hr₁₂ : r₁ < r₂) :
    ∃ ρ δ : ℝ, 0 < δ ∧ r₁ < ρ - 2 * δ ∧ ρ + 2 * δ < r₂ ∧
      ∀ a ∈ F, ¬ (ρ - 2 * δ ≤ a ∧ a ≤ ρ + 2 * δ) := by
  classical
  let Sin : Finset ℝ := F.filter (fun a => r₁ < a ∧ a < r₂)
  by_cases hne : Sin.Nonempty
  · set m : ℝ := Sin.min' hne
    have hm_mem : m ∈ Sin := Finset.min'_mem Sin hne
    have hm_in : r₁ < m ∧ m < r₂ := (Finset.mem_filter.mp hm_mem).2
    refine ⟨(r₁ + m) / 2, (m - r₁) / 8, by linarith, by linarith, by linarith, ?_⟩
    intro a haF ⟨hlo, hhi⟩
    have ha_in : a ∈ Sin := Finset.mem_filter.mpr ⟨haF, by linarith, by linarith⟩
    have hle : m ≤ a := Finset.min'_le Sin a ha_in
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨(r₁ + r₂) / 2, (r₂ - r₁) / 8, by linarith, by linarith, by linarith, ?_⟩
    intro a haF ⟨hlo, hhi⟩
    have ha_in : a ∈ Sin := Finset.mem_filter.mpr ⟨haF, by linarith, by linarith⟩
    rw [hne] at ha_in
    exact Finset.notMem_empty a ha_in

private theorem collar_ivt_barrier {M : Type*} (t₁ T ρ δ : ℝ) (U_A Ω : Set M) (Φ : M → ℝ → ℝ)
    (hδ : 0 < δ)
    (hcont : ∀ y : M, ContinuousOn (Φ y) (Set.Ico t₁ T))
    (hcollar : ∀ y : M, ∀ t ∈ Set.Ico t₁ T, ρ - δ / 2 ≤ Φ y t ∧ Φ y t ≤ ρ + δ / 2 → y ∈ U_A)
    (hinit : ∀ y ∈ Ω, Φ y t₁ < ρ + δ / 2)
    (hcap : ∀ y ∈ Ω ∩ U_A, ∀ t ∈ Set.Ico t₁ T, Φ y t < ρ + δ / 2) :
    (∀ y ∈ Ω, ∀ t ∈ Set.Ico t₁ T, Φ y t < ρ + δ / 2) ∧
    ((∀ y ∈ U_A, ∀ t ∈ Set.Ico t₁ T, ρ - 2 * δ < Φ y t) →
      ∀ w : M, w ∉ Ω → ρ + δ / 2 < Φ w t₁ → ∀ t ∈ Set.Ico t₁ T, ρ - 2 * δ < Φ w t) := by
  constructor
  · intro y hyΩ t ht
    by_contra hge
    push Not at hge
    have hsub : Set.Icc t₁ t ⊆ Set.Ico t₁ T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hmem : ρ + δ / 2 ∈ Set.Icc (Φ y t₁) (Φ y t) := ⟨(hinit y hyΩ).le, hge⟩
    obtain ⟨s, hs, hΦs⟩ := intermediate_value_Icc ht.1 ((hcont y).mono hsub) hmem
    have hyUA : y ∈ U_A := hcollar y s (hsub hs) ⟨by linarith, by linarith⟩
    exact absurd hΦs (ne_of_lt (hcap y ⟨hyΩ, hyUA⟩ s (hsub hs)))
  · intro hlow w _ hw_init t ht
    by_contra hle
    push Not at hle
    have hsub : Set.Icc t₁ t ⊆ Set.Ico t₁ T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hmem : ρ + δ / 2 ∈ Set.Icc (Φ w t) (Φ w t₁) := ⟨by linarith, hw_init.le⟩
    obtain ⟨s, hs, hΦs⟩ := intermediate_value_Icc' ht.1 ((hcont w).mono hsub) hmem
    have hwUA : w ∈ U_A := hcollar w s (hsub hs) ⟨by linarith, by linarith⟩
    exact absurd (hlow w hwUA t ht) (not_lt.mpr hle)

/-- Appendix B, Lemma B.1(3) & Proposition B.2: Metric compactness from assumed uniform packing
bounds, finiteness of subsets with no accumulation point anywhere in compact `K`, finite-set
annulus gap selection, and IVT continuous-time collar barrier preventing interior escape and
exterior penetration (does not construct the collar). -/
theorem prop_B2_volume_packing_compactness_and_collar_barrier :
    (∀ {X : Type*} [MetricSpace X] [CompleteSpace X] (K : Set X),
      IsClosed K →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s : Finset X,
        (s : Set X) ⊆ K → (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ dist x y) → s.card ≤ N) →
      IsCompact K) ∧
    (∀ {X : Type*} [MetricSpace X] (K S : Set X),
      IsCompact K →
      (∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∩ S ⊆ {x}) →
      (S ∩ K).Finite) ∧
    (∀ (r₁ r₂ : ℝ) (F : Finset ℝ),
      0 < r₁ → r₁ < r₂ →
      ∃ ρ δ : ℝ, 0 < δ ∧ r₁ < ρ - 2 * δ ∧ ρ + 2 * δ < r₂ ∧
        ∀ a ∈ F, ¬ (ρ - 2 * δ ≤ a ∧ a ≤ ρ + 2 * δ)) ∧
    (∀ {M : Type*} (t₁ T ρ δ : ℝ) (U_A Ω : Set M) (Φ : M → ℝ → ℝ),
      t₁ < T → 0 < δ →
      (∀ y : M, ContinuousOn (Φ y) (Set.Ico t₁ T)) →
      (∀ y : M, ∀ t ∈ Set.Ico t₁ T, ρ - δ / 2 ≤ Φ y t ∧ Φ y t ≤ ρ + δ / 2 → y ∈ U_A) →
      (∀ y ∈ Ω, Φ y t₁ < ρ + δ / 2) →
      (∀ y ∈ Ω ∩ U_A, ∀ t ∈ Set.Ico t₁ T, Φ y t < ρ + δ / 2) →
      (∀ y ∈ Ω, ∀ t ∈ Set.Ico t₁ T, Φ y t < ρ + δ / 2) ∧
      ((∀ y ∈ U_A, ∀ t ∈ Set.Ico t₁ T, ρ - 2 * δ < Φ y t) →
        ∀ w : M, w ∉ Ω → ρ + δ / 2 < Φ w t₁ → ∀ t ∈ Set.Ico t₁ T, ρ - 2 * δ < Φ w t)) :=
  ⟨fun K hK hpack => isCompact_of_packing_bound K hK hpack,
   fun K S hK hdisc => discrete_in_compact_finite K S hK hdisc,
   fun r₁ r₂ F _ hr₁₂ => regular_annulus_gap r₁ r₂ F hr₁₂,
   fun t₁ T ρ δ U_A Ω Φ _ hδ hcont hcollar hinit hcap =>
     collar_ivt_barrier t₁ T ρ δ U_A Ω Φ hδ hcont hcollar hinit hcap⟩

end LocalRicciScalar4D
