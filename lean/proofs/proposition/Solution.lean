import Target
import DegreeGap

open DeterministicSimplicialDegreeTypes

private def rootRec {V : Type} [DecidableEq V] (root : V)
    (label : ℕ → Finset V → V) : ℕ → Finset (Finset V) :=
  Nat.rec (motive := fun _ => Finset (Finset V)) {{root}}
    (fun step current =>
      current ∪ current.biUnion (fun parent =>
        parent.powerset.image (fun face => insert (label (step + 1) parent) face)))

private theorem complex_eq {V : Type} [DecidableEq V] (root : V)
    (label : ℕ → Finset V → V) (n : ℕ) :
    rootRec root label n = dsc root label n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : rootRec root label (n + 1) =
        rootRec root label n ∪ (rootRec root label n).biUnion (fun parent =>
          parent.powerset.image (fun face => insert (label (n + 1) parent) face)) := rfl
    rw [step, ih, dsc]

private def vertexDegrees {V : Type} [DecidableEq V] (faces : Finset (Finset V)) : Finset ℕ :=
  (faces.filter (fun vertex => vertex.card = 1)).image (fun vertex =>
    (faces.filter (fun edge => vertex ⊆ edge ∧ edge.card = 2)).card)

private theorem mem_vertex_degrees {V : Type} [DecidableEq V]
    (faces : Finset (Finset V)) (k : ℕ) :
    k ∈ vertexDegrees faces ↔ k ∈ degreeSet faces 0 := by
  simp only [vertexDegrees, Finset.mem_image, Finset.mem_filter, degreeSet, Set.mem_ofPred_eq, zero_add]
  constructor
  · rintro ⟨vertex, ⟨in_faces, cardinality⟩, equality⟩
    refine ⟨vertex, in_faces, cardinality, ?_⟩
    simpa [upperDegree, cardinality] using equality
  · rintro ⟨vertex, in_faces, cardinality, equality⟩
    refine ⟨vertex, ⟨in_faces, cardinality⟩, ?_⟩
    simpa [upperDegree, cardinality] using equality

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ root label injective avoids_root n lower
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  change ∃ largest second : ℕ,
    largest ∈ vertexDegrees (rootRec root label (m + 2)) ∧
    second ∈ vertexDegrees (rootRec root label (m + 2)) ∧
    second < largest ∧
    (∀ k ∈ vertexDegrees (rootRec root label (m + 2)), k ≤ largest) ∧
    (∀ k ∈ vertexDegrees (rootRec root label (m + 2)), k < largest → k ≤ second) ∧
    largest - second =
      Finset.sum (Finset.range (m + 1)) (fun j => Nat.choose m j * Nat.factorial (m - j))
  rw [complex_eq]
  simp only [mem_vertex_degrees, vertex_degree_types root label injective avoids_root,
    Set.mem_ofPred_eq]
  have strict := strict_gap m
  refine ⟨g (m + 1) 1, g m 2, ?_, ?_, strict, ?_, ?_, ?_⟩
  · exact Or.inr ⟨m + 1, 1, by omega, by omega, rfl⟩
  · exact Or.inr ⟨m, 2, by omega, by omega, rfl⟩
  · intro k hk
    rcases ordered_degree_types m k hk with rfl | le
    · exact le_rfl
    · omega
  · intro k hk lower
    rcases ordered_degree_types m k hk with rfl | le
    · omega
    · exact le
  · have gap := gap_value m
    omega
