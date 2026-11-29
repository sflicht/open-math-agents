import Mathlib.Data.Finset.Card

namespace OMA.BinaryWitness

/-- Each root sends to an ordinary prime with a unique supplier. An incoming supplier
outside the roots already supplies each root. Count the resulting disjoint prime sets. -/
theorem disjoint_children {P R : Finset ℕ} {sends : ℕ → ℕ → Prop}
    (rootSubset : R ⊆ P)
    (incoming : ∀ r ∈ R, ∃ s ∈ P, s ∉ R ∧ sends s r)
    (outgoing : ∀ r ∈ R, ∃ q ∈ P, sends r q ∧ ∀ s ∈ P, sends s q → s = r) :
    ∃ T ⊆ P, Disjoint R T ∧ T.card = R.card ∧ 2 * R.card ≤ P.card := by
  classical
  have select (r : ℕ) : ∃ q, r ∈ R →
      q ∈ P ∧ sends r q ∧ ∀ s ∈ P, sends s q → s = r := by
    by_cases hr : r ∈ R
    · obtain ⟨q, hq⟩ := outgoing r hr
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose f hf using select
  have inj : Set.InjOn f R := by
    intro r hr s hs same
    exact (hf s hs).2.2 r (rootSubset hr) (same ▸ (hf r hr).2.1)
  have apart : Disjoint R (R.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq him
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp him
    obtain ⟨s, hs, off, edge⟩ := incoming _ hq
    exact off ((hf r hr).2.2 s hs edge ▸ hr)
  have sub : R.image f ⊆ P := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    exact (hf r hr).1
  have card := Finset.card_le_card (Finset.union_subset rootSubset sub)
  rw [Finset.card_union_of_disjoint apart, Finset.card_image_of_injOn inj] at card
  exact ⟨R.image f, sub, apart, Finset.card_image_of_injOn inj, by omega⟩

#print axioms disjoint_children
end OMA.BinaryWitness
