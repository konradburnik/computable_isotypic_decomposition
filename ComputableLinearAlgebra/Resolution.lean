import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.Prod

/-! The resolution-of-identity argument from Section 1. -/

namespace ComputableLinearAlgebra

open LinearMap Module

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]

/-- Pairwise annihilating projections that sum to the identity. -/
structure IsResolution (P : I → End K V) : Prop where
  idempotent : ∀ i, IsIdempotentElem (P i)
  annihilate : ∀ i j, i ≠ j → P i * P j = 0
  sum_eq_one : ∑ i, P i = 1

namespace IsResolution

variable {P : I → End K V} (h : IsResolution P)

include h in
theorem apply_range (i j : I) (x : LinearMap.range (P j)) (hij : i ≠ j) :
    P i x = 0 := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy]
  exact DFunLike.congr_fun (h.annihilate i j hij) y

include h in
theorem apply_own_range (i : I) (x : LinearMap.range (P i)) : P i x = x := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy]
  exact DFunLike.congr_fun (h.idempotent i).eq y

/-- The isomorphism sends a vector to its uniquely determined projected components. -/
noncomputable def decompose : V ≃ₗ[K] (∀ i, LinearMap.range (P i)) := by
  classical
  let split : V →ₗ[K] (∀ i, LinearMap.range (P i)) :=
    LinearMap.pi fun i => (P i).rangeRestrict
  let join : (∀ i, LinearMap.range (P i)) →ₗ[K] V :=
    ∑ i, (LinearMap.range (P i)).subtype.comp (LinearMap.proj i)
  refine LinearEquiv.ofLinearMap split join ?_ ?_
  · apply LinearMap.ext
    intro x
    funext i
    apply Subtype.ext
    change (P i (join x) : V) = x i
    simp only [join, LinearMap.sum_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.proj_apply, map_sum]
    rw [Finset.sum_eq_single i (fun j _ hj => h.apply_range i j (x j) hj.symm)
      (by simp)]
    exact h.apply_own_range i (x i)
  · apply LinearMap.ext
    intro x
    change join (split x) = x
    change (∑ i, (LinearMap.range (P i)).subtype.comp (LinearMap.proj i)) (split x) = x
    simp only [LinearMap.sum_apply]
    change (∑ i, P i x) = x
    simpa only [LinearMap.sum_apply, Module.End.one_apply] using
      DFunLike.congr_fun h.sum_eq_one x

@[simp] theorem decompose_apply (x : V) (i : I) :
    ((h.decompose x i : LinearMap.range (P i)) : V) = P i x := rfl

@[simp] theorem decompose_symm_apply (x : ∀ i, LinearMap.range (P i)) :
    h.decompose.symm x = ∑ i, (x i : V) := by
  classical
  change (∑ i, (LinearMap.range (P i)).subtype.comp (LinearMap.proj i)) x = _
  simp

omit [Fintype I] in
/-- Each range is invariant under every member of the commutant. -/
theorem mapsTo_range {A : End K V} (i : I) (hA : Commute A (P i))
    {x : V} (hx : x ∈ LinearMap.range (P i)) : A x ∈ LinearMap.range (P i) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨A y, (DFunLike.congr_fun hA.eq y).symm⟩

variable {J : I → Type*}

/-- Concatenate the supplied bases of the projected ranges. -/
noncomputable def concatBasis (b : ∀ i, Basis (J i) K (LinearMap.range (P i))) :
    Basis (Σ i, J i) K V :=
  (Pi.basis b).map h.decompose.symm

@[simp] theorem concatBasis_apply (b : ∀ i, Basis (J i) K (LinearMap.range (P i)))
    (j : Σ i, J i) : h.concatBasis b j = b j.1 j.2 := by
  classical
  rw [concatBasis, Basis.map_apply, Pi.basis_apply, decompose_symm_apply]
  rw [Finset.sum_eq_single j.1]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

/-- In the concatenated basis, the matrix of a commuting endomorphism has zero
entries between different blocks. -/
theorem concatBasis_toMatrix_offBlock [Fintype (Σ i, J i)] [DecidableEq (Σ i, J i)]
    (b : ∀ i, Basis (J i) K (LinearMap.range (P i))) (A : End K V)
    (hA : ∀ i, Commute A (P i)) (i j : Σ i, J i) (hij : i.1 ≠ j.1) :
    LinearMap.toMatrix (h.concatBasis b) (h.concatBasis b) A i j = 0 := by
  rw [LinearMap.toMatrix_apply, concatBasis_apply, concatBasis, Basis.map_repr]
  change ((Pi.basis b).repr (h.decompose (A (b j.1 j.2)))) i = 0
  rw [Pi.basis_repr]
  have hx : h.decompose (A (b j.1 j.2)) i.1 = 0 := by
    apply Subtype.ext
    rw [decompose_apply]
    exact h.apply_range i.1 j.1
      ⟨A (b j.1 j.2), mapsTo_range j.1 (hA j.1) (b j.1 j.2).property⟩ hij
  rw [hx, map_zero]
  rfl

/-- Express the block matrix explicitly as a conjugation between the two bases. -/
theorem concatBasis_conjugation {L : Type*} [Fintype L] [DecidableEq L]
    [Fintype (Σ i, J i)] [DecidableEq (Σ i, J i)]
    (b : ∀ i, Basis (J i) K (LinearMap.range (P i))) (e : Basis L K V) (A : End K V) :
    e.toMatrix (h.concatBasis b) * (LinearMap.toMatrix (h.concatBasis b) (h.concatBasis b) A) =
      (LinearMap.toMatrix e e A) * e.toMatrix (h.concatBasis b) := by
  have he (c : Basis (Σ i, J i) K V) :
      e.toMatrix c = LinearMap.toMatrix c e LinearMap.id := by
    ext i j
    simp [LinearMap.toMatrix_apply, Basis.toMatrix_apply]
  rw [he, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  simp

end IsResolution

end ComputableLinearAlgebra
