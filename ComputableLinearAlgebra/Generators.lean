import ComputableLinearAlgebra.Arithmetic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.GroupTheory.OrderOfElement

/-! Recovering the representing matrices from the generator names by increasing
word length in the Cayley graph (Section 5). -/

namespace ComputableLinearAlgebra

variable {G : Type*} [Group G] [DecidableEq G] [Finite G]

private def wordsAtLength (S : List G) : ℕ → List (List G)
  | 0 => [[]]
  | k + 1 => S.flatMap fun s => (wordsAtLength S k).map (List.cons s)

omit [Group G] [DecidableEq G] [Finite G] in
private theorem word_mem_at_length {S u : List G} (h : ∀ s ∈ u, s ∈ S) :
    u ∈ wordsAtLength S u.length := by
  induction u with
  | nil => simp [wordsAtLength]
  | cons s u ih =>
    rw [List.length_cons, wordsAtLength, List.mem_flatMap]
    refine ⟨s, h s (by simp), List.mem_map.mpr ⟨u, ih ?_, rfl⟩⟩
    exact fun t ht => h t (List.mem_cons_of_mem _ ht)

omit [Group G] [DecidableEq G] [Finite G] in
private theorem mem_generators_of_word {S u : List G} {k : ℕ}
    (hu : u ∈ wordsAtLength S k) : ∀ s ∈ u, s ∈ S := by
  induction k generalizing u with
  | zero =>
    simp [wordsAtLength] at hu
    subst u
    simp
  | succ k ih =>
    rw [wordsAtLength, List.mem_flatMap] at hu
    obtain ⟨s, hs, hu⟩ := hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hs
    · exact ih hv t ht

private def wordAtStage (S : List G) (g : G) (k : ℕ) : Option (List G) :=
  (wordsAtLength S k).find? fun w => decide (w.prod = g)

/-- Existence of a word is proved from generation. The executable search queries
the finite Cayley table in order of increasing word length. -/
private theorem exists_wordAtStage (S : List G)
    (hS : Subgroup.closure {s | s ∈ S} = ⊤) (g : G) :
    ∃ k, (wordAtStage S g k).isSome = true := by
  have hm : g ∈ Submonoid.closure {s | s ∈ S} := by
    rw [← Subgroup.closure_toSubmonoid_of_finite, hS]
    trivial
  obtain ⟨u, hu, hg⟩ := Submonoid.exists_list_of_mem_closure hm
  refine ⟨u.length, ?_⟩
  cases h : wordAtStage S g u.length with
  | some => rfl
  | none =>
    exact False.elim ((List.find?_eq_none.mp h u (word_mem_at_length hu)) (decide_eq_true hg))

def generatorWord (S : List G) (hS : Subgroup.closure {s | s ∈ S} = ⊤) (g : G) :
    List G :=
  let k := Nat.find (exists_wordAtStage S hS g)
  (wordAtStage S g k).get (Nat.find_spec (exists_wordAtStage S hS g))

theorem generatorWord_spec (S : List G) (hS : Subgroup.closure {s | s ∈ S} = ⊤) (g : G) :
    (generatorWord S hS g).prod = g ∧ ∀ s ∈ generatorWord S hS g, s ∈ S := by
  let k := Nat.find (exists_wordAtStage S hS g)
  have he : wordAtStage S g k = some (generatorWord S hS g) := by
    exact (Option.some_get _).symm
  have hl := List.mem_of_find?_eq_some
    (p := fun u : List G => decide (u.prod = g)) (l := wordsAtLength S k) he
  have hp := List.find?_some
    (p := fun u : List G => decide (u.prod = g)) (l := wordsAtLength S k) he
  exact ⟨of_decide_eq_true hp, mem_generators_of_word hl⟩

open Matrix

def mulMatrixName {n : ℕ} (a b : ℕ → Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℚ :=
  fun i j => sumName n (fun l => mulName (fun t => a t i l) (fun t => b t l j)) k

theorem mulMatrixName_correct {n : ℕ} {a b : ℕ → Matrix (Fin n) (Fin n) ℚ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (ha : IsMatrixName a A) (hb : IsMatrixName b B) :
    IsMatrixName (mulMatrixName a b) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sumName_correct fun l => mulName_correct (ha i l) (hb l j)

/-- Products of the generator matrices are computed on names. -/
def wordMatrixName {n : ℕ} (q : G → ℕ → Matrix (Fin n) (Fin n) ℚ) :
    List G → ℕ → Matrix (Fin n) (Fin n) ℚ
  | [] => fun _ => 1
  | s :: w => mulMatrixName (q s) (wordMatrixName q w)

omit [DecidableEq G] [Finite G] in
theorem wordMatrixName_correct {n : ℕ} {q : G → ℕ → Matrix (Fin n) (Fin n) ℚ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (w : List G)
    (hq : ∀ s ∈ w, IsMatrixName (q s) (ρ s)) :
    IsMatrixName (wordMatrixName q w) (ρ w.prod) := by
  induction w with
  | nil =>
    intro i j
    rw [List.prod_nil, map_one]
    by_cases h : i = j <;> simpa [wordMatrixName, Matrix.one_apply, h]
      using constName_correct (if h : i = j then (1 : ℚ) else 0)
  | cons s w ih =>
    rw [List.prod_cons, map_mul, wordMatrixName]
    exact mulMatrixName_correct (hq s (by simp))
      (ih fun t ht => hq t (List.mem_cons_of_mem _ ht))

theorem generatorMatrixName_correct {n : ℕ} {q : G → ℕ → Matrix (Fin n) (Fin n) ℚ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (S : List G)
    (hS : Subgroup.closure {s | s ∈ S} = ⊤)
    (hq : ∀ s ∈ S, IsMatrixName (q s) (ρ s)) (g : G) :
    IsMatrixName (wordMatrixName q (generatorWord S hS g)) (ρ g) := by
  obtain ⟨hp, hm⟩ := generatorWord_spec S hS g
  have hh := wordMatrixName_correct ρ (generatorWord S hS g) (fun s hs => hq s (hm s hs))
  rw [hp] at hh
  exact hh

end ComputableLinearAlgebra
