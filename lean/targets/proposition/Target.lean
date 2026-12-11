import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [DecidableEq V] (root : V) (label : ℕ → Finset V → V),
    Function.Injective (Function.uncurry label) →
    (∀ step parent, label step parent ≠ root) →
    ∀ (n : ℕ), 2 ≤ n →
      let complex : ℕ → Finset (Finset V) :=
        Nat.rec (motive := fun _ => Finset (Finset V))
          {{root}}
          (fun step current =>
            current ∪ current.biUnion (fun parent =>
              parent.powerset.image (fun face => insert (label (step + 1) parent) face)))
      let faces := complex n
      let degrees : Finset ℕ :=
        (faces.filter (fun vertex => vertex.card = 1)).image (fun vertex =>
          (faces.filter (fun edge => vertex ⊆ edge ∧ edge.card = 2)).card)
      let m := n - 2
      ∃ largest second : ℕ,
        largest ∈ degrees ∧
        second ∈ degrees ∧
        second < largest ∧
        (∀ k ∈ degrees, k ≤ largest) ∧
        (∀ k ∈ degrees, k < largest → k ≤ second) ∧
        largest - second =
          Finset.sum (Finset.range (m + 1)) (fun j => Nat.choose m j * Nat.factorial (m - j))
