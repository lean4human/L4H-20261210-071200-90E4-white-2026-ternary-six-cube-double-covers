import Mathlib

/-- A proper box in the ternary six-cube. -/
structure WhiteSixBox where
  side : Fin 6 → Finset (Fin 3)
  side_nonempty : ∀ i, (side i).Nonempty
  side_proper : ∀ i, side i ≠ Finset.univ

/-- The Cartesian product of the six sides. -/
def WhiteSixBox.pts (box : WhiteSixBox) : Finset (Fin 6 → Fin 3) :=
  Fintype.piFinset box.side

/-- Every exact double cover has at least 64 box occurrences. -/
def wishpool_target_prop : Prop :=
  ∀ boxes : Multiset WhiteSixBox,
    (∀ x : Fin 6 → Fin 3, boxes.countP (fun b => x ∈ b.pts) = 2) →
      64 ≤ boxes.card
