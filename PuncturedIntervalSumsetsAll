import Mathlib


/-!
# A literate Lean development of Fourier criteria, punctured intervals, and affine rigidity

This is the single-file Lean 4 certificate for the article *Fourier Criteria,
Punctured Intervals, and Affine Rigidity for Sumsets in Z/2kZ*.  It is written
in the spirit of Donald E. Knuth's literate programming: the file is meant to
be read from top to bottom as one essay.  Every chapter explains the
mathematical object, the question being answered, and the strategy of the
argument before the Lean commands that formalise it.  The code and the prose
are two views of the same development, not two unrelated documents.

## The problem

For a finite cyclic group G = Z/2kZ and a half-sized subset A of G, write
comp A = G \ A.  For a unit v of Z/2kZ the paper studies the sumset
A + v · comp A.  The central question is when the sumset property holds:

  A + v · comp A = Z/2kZ                  for every unit v != -1,
  A - comp A    = (Z/2kZ) \ {0}           for v = -1.

The second clause reflects the elementary fact that 0 is never of the form
a - b with a in A and b outside A.  Lemma `missing_iff_affine_stabilizer`
turns the absence of a residue in A + v · comp A into the existence of an
affine symmetry e_{u,-v}(x) = -v x + u of A.  Thus the sumset property is
exactly the statement that A has no nontrivial affine stabilizer, apart from
the unavoidable missing zero at v = -1.

The certificate develops four interlocking toolkits:

* boundary cuts ∂_A(d) = |A \ (A+d)| and the associated affine-rigidity
  arguments, used to classify punctured intervals;
* exact finite Fourier identities (Parseval, inversion, representation counts,
  the modulus defect, and additive energy), used to obtain quantitative
  criteria for the sumset property;
* real-analytic estimates comparing the first and third Fourier frequencies,
  which yield explicit thresholds k0(s) and k >= 10r;
* explicit constructions and counterexamples, used to show sharpness and to
  rule out uniform or periodic strengthenings of the theorems.

## Reading guide

The chapters are arranged in the order of the article:

* **Part I — Introduction and Fourier criteria (Sections 1–2).**
  Chapter 1 sets up sumsets, boundary cuts and affine stabilizers;
  Chapter 2 develops Fourier inversion, Parseval and representation counts,
  and records the sumset-property definition and preliminary lemmas;
  Chapter 3 proves the exact sum-of-squares identity and the positive
  modulus-defect criterion; Chapter 4 proves the finite-gcd lemma needed
  for the `v = -1` branch; Chapter 5 treats the `v = -1` and `v = +1`
  branches of the exact criterion; Chapter 6 proves the single-coefficient
  criterion; Chapter 7 treats the additive-energy gap.

* **Part II — Hole perturbations (Section 3).**
  Chapter 8 provides the boundary-cut, hole-set and swapped-set
  infrastructure needed by the perturbation theorems; Chapter 9 gives the
  real-analytic thresholds and circular-frequency helpers;
  Chapter 10 proves the full non-antipodal punctured-interval theorem;
  Chapter 11 develops antipodal hole sets; Chapter 12 proves the
  arithmetic-progression formula; Chapter 13 records the explicit AP
  counterexamples.

* **Part III — Boundary cuts and sharp small-k classification (Section 4).**
  Chapter 14 proves interval coverage and the arbitrary finite-support
  theorem; Chapter 15 proves the exact boundary-cut equality; Chapter 16
  gives the exact single-hole boundary formula; Chapter 17 classifies the
  principal set `A_{2}`; Chapter 18 proves the complete single-hole
  classification; Chapter 19 presents the `(m-1,m,m+1)` obstruction family.

* **Part IV — Auxiliary questions and endpoint estimates (Section 5).**
  Chapter 20 proves the sharp Ruzsa-distance bound `7k/4`; Chapter 21
  computes the exact additive energy of single-hole antipodal sets;
  Chapter 22 proves the endpoint representation bounds for the special set;
  Chapter 23 establishes their sharpness.

## Conventions and verification status

General group statements use a finite additive abelian group `G`; concrete
applications use `ZMod (2 * k)`.  Additive characters are written with
`ZMod.stdAddChar`, and `zeta k` denotes exp(iπ/k).  A "unit" is an element of
`(ZMod n)ˣ`.  The article writes `comp A` for the complement; in Lean this is
`univ \ A` or `Aᶜ`.

The file imports only Mathlib.  Every theorem is checked by the Lean kernel;
there is no `sorry`, no `admit`, no user-declared axiom, and no unverified
placeholder.  The `#print axioms` audit of the principal declarations
reports only the standard axioms `propext`, `Classical.choice`, and
`Quot.sound`.  The development was compiled with Lean 4.33.1 and the Mathlib
snapshot of this environment.
-/
/-!
# Part I. Introduction and Fourier criteria (article Sections 1–2)
-/

/-!
# Chapter 1. Sumsets, boundary cuts and affine stabilizers

*Source module: `PuncturedIntervalSumsets.lean`.*

We begin with the two notions that organise the whole development: the
sumset `A + B` of finite subsets of an additive group, and the boundary cut
`∂_A(d) = |A \ (A + d)|`.  The main result of this chapter is the
sumset-stabilizer dictionary: a residue `u` is absent from `A + v · comp A`
exactly when the affine map `x ↦ u - v x` stabilises `A`.  In a cyclic group
we encode the linear part of affine maps by `mulUnitAddEquiv v`; boundary
cuts are invariant under translations and under affine automorphisms, which
turns boundary data into a test for the absence of symmetries.
-/


set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

open Finset

namespace PuncturedIntervalSumsets

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Sumset of two finite subsets of an additive group. -/
def sumset (A B : Finset G) : Finset G :=
  A.biUnion fun a => B.image fun b => a + b

@[simp]
lemma mem_sumset {A B : Finset G} {x : G} :
    x ∈ sumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x := by
  unfold sumset
  simp only [mem_biUnion, mem_image]

/-- Affine boundary cut `∂_A(d) = |A \ (A+d)|`. -/
def boundary (A : Finset G) (d : G) : ℕ :=
  (A.filter fun a => a - d ∉ A).card

/-- Translation invariance of `∂`. -/
lemma boundary_translate (A : Finset G) (t d : G) :
    boundary (A.image fun x => x + t) d = boundary A d := by
  unfold boundary
  have hset :
      (A.image (fun x => x + t)).filter (fun a => a - d ∉ A.image (fun x => x + t))
        = (A.filter (fun a => a - d ∉ A)).image (fun a => a + t) := by
    ext x
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
      refine ⟨a, ⟨ha, ?_⟩, rfl⟩
      intro hsub
      apply hnot
      refine ⟨a - d, hsub, ?_⟩
      abel
    · rintro ⟨a, ⟨ha, hnot⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      rintro ⟨b, hb, hbt⟩
      apply hnot
      have h : b = a - d := by
        have ht' : b + t = (a - d) + t := by
          calc
            b + t = (a + t) - d := hbt
            _ = (a - d) + t := by abel
        exact add_right_cancel ht'
      rw [h] at hb
      exact hb
  rw [hset]
  have hinj : Function.Injective (fun a : G => a + t) := by
    intro a b h
    exact add_right_cancel h
  exact card_image_of_injective _ hinj

/-- Dilation rescales the argument of `∂`. -/
lemma boundary_dilate (A : Finset G) (e : G ≃+ G) (d : G) :
    boundary (A.image e) (e d) = boundary A d := by
  unfold boundary
  have hset :
      (A.image e).filter (fun a => a - e d ∉ A.image e)
        = (A.filter (fun a => a - d ∉ A)).image e := by
    ext y
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      intro hsub
      apply hnot
      refine ⟨x - d, hsub, ?_⟩
      simp
    · rintro ⟨x, ⟨hx, hnot⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rintro ⟨z, hz, hz_eq⟩
      apply hnot
      have hz' : z = x - d := by
        apply e.injective
        calc
          e z = e x - e d := hz_eq
          _ = e (x - d) := by simp
      rw [hz'] at hz
      exact hz
  rw [hset]
  exact card_image_of_injective _ e.injective

/-- The boundary cut is invariant under translation by `t` and dilation by `e`. -/
lemma boundary_invariant_of_affine {A : Finset G} {e : G ≃+ G} {u : G}
    (hA : A.image (fun x => e x + u) = A) (d : G) :
    boundary A d = boundary A (e.symm d) := by
  calc
    boundary A d = boundary (A.image (fun x => e x + u)) d := by rw [hA]
    _ = boundary (A.image e) d := by
      have ht := boundary_translate (A.image e) u d
      simpa only [Finset.image_image, Function.comp_def] using ht
    _ = boundary A (e.symm d) := by
      have hd := boundary_dilate A e (e.symm d)
      simpa using hd

/-! The central dictionary: a missing residue in `sumset A (C.image e)` is
equivalent to `u - e(a)` preserving `A`.  The proof notes that the map
`a ↦ u - e a` is injective because `e` is an additive equivalence, and then
compares complements elementwise. -/

/-- Missing a residue in `A + a·(comp A)` is equivalent to an affine stabilizer. -/
theorem missing_iff_affine_stabilizer
    (A C : Finset G) (hC : C = univ \ A) (e : G ≃+ G) (u : G) :
    u ∉ sumset A (C.image e) ↔ A.image (fun a => u - e a) = A := by
  classical
  let f : G → G := fun x => u - e x
  have hf : Function.Injective f := by
    intro x y hxy
    have h1 : u - e x = u - e y := hxy
    have h2 : e x = e y := by
      have := congrArg (fun z => u - z) h1
      simpa using this
    exact e.injective h2
  have hCmem : ∀ x, x ∈ C ↔ x ∉ A := by
    intro x
    rw [hC]
    simp
  constructor
  · intro hmiss
    have hsubC : C.image f ⊆ C := by
      intro x hx
      rcases mem_image.mp hx with ⟨c, hc, rfl⟩
      rw [hCmem]
      intro hmemA
      apply hmiss
      rw [mem_sumset]
      refine ⟨u - e c, hmemA, e c, ?_, ?_⟩
      · exact mem_image.mpr ⟨c, hc, rfl⟩
      · abel
    have hcardC : (C.image f).card = C.card := card_image_of_injective C hf
    have heqC : C.image f = C := by
      exact Finset.eq_of_subset_of_card_le hsubC (le_of_eq hcardC.symm)
    have hsubA : A.image f ⊆ A := by
      intro x hx
      rcases mem_image.mp hx with ⟨a, ha, rfl⟩
      by_contra hnotA
      have hxc : f a ∈ C := by
        rw [hCmem]
        exact hnotA
      rw [← heqC] at hxc
      rcases mem_image.mp hxc with ⟨c, hc, hfc⟩
      have hca : c = a := hf hfc
      subst c
      exact (hCmem a).mp hc ha
    have hcardA : (A.image f).card = A.card := card_image_of_injective A hf
    exact Finset.eq_of_subset_of_card_le hsubA (le_of_eq hcardA.symm)
  · intro hfix hmem
    rw [mem_sumset] at hmem
    rcases hmem with ⟨a, ha, b, hb, hab⟩
    rcases mem_image.mp hb with ⟨c, hc, rfl⟩
    have hfa : f c ∈ A := by
      have haeq : a = f c := by
        dsimp [f]
        exact eq_sub_iff_add_eq.mpr hab
      rw [← haeq]
      exact ha
    have hfa' : f c ∈ A.image f := by
      rw [hfix]
      exact hfa
    rcases mem_image.mp hfa' with ⟨a', ha', hfa'_eq⟩
    have hca' : c = a' := hf hfa'_eq.symm
    subst c
    exact (hCmem a').mp hc ha'

end PuncturedIntervalSumsets


namespace ZModInstantiation

open PuncturedIntervalSumsets

variable {n : ℕ} [NeZero n]

/-- Multiplication by a unit of `ZMod n` as an additive equivalence. -/
def mulUnitAddEquiv (v : (ZMod n)ˣ) : ZMod n ≃+ ZMod n where
  toFun x := (v : ZMod n) * x
  invFun x := ((v⁻¹ : (ZMod n)ˣ) : ZMod n) * x
  left_inv x := by
    have hv : ((v⁻¹ : (ZMod n)ˣ) : ZMod n) * (v : ZMod n) = 1 := by
      simpa using congrArg (fun u : (ZMod n)ˣ => (u : ZMod n)) v.inv_mul
    calc
      ((v⁻¹ : (ZMod n)ˣ) : ZMod n) * ((v : ZMod n) * x)
          = (((v⁻¹ : (ZMod n)ˣ) : ZMod n) * (v : ZMod n)) * x := by rw [mul_assoc]
      _ = x := by rw [hv, one_mul]
  right_inv x := by
    have hv : ((v : ZMod n) * ((v⁻¹ : (ZMod n)ˣ) : ZMod n)) = 1 := by
      simpa using congrArg (fun u : (ZMod n)ˣ => (u : ZMod n)) v.mul_inv
    calc
      (v : ZMod n) * (((v⁻¹ : (ZMod n)ˣ) : ZMod n) * x)
          = (((v : ZMod n) * ((v⁻¹ : (ZMod n)ˣ) : ZMod n))) * x := by rw [mul_assoc]
      _ = x := by rw [hv, one_mul]
  map_add' x y := by ring

/-- For `G = ZMod n`, affine invariance of `∂` gives
`∂_A(v)=∂_A(1)=∂_A(v⁻¹)` whenever multiplication by the unit `v`,
followed by a translation, stabilizes `A`. -/
lemma boundary_unit_mul (A : Finset (ZMod n)) (v : (ZMod n)ˣ) (u : ZMod n)
    (hA : A.image (fun x => (v : ZMod n) * x + u) = A) :
    boundary A (v : ZMod n) = boundary A 1 ∧
      boundary A 1 = boundary A ((v⁻¹ : (ZMod n)ˣ) : ZMod n) := by
  let e : ZMod n ≃+ ZMod n := mulUnitAddEquiv v
  have hA' : A.image (fun x => e x + u) = A := by
    simpa [e, mulUnitAddEquiv] using hA
  constructor
  · have h := boundary_invariant_of_affine hA' (e 1)
    have he1 : e 1 = (v : ZMod n) := by simp [e, mulUnitAddEquiv]
    have hs : e.symm (v : ZMod n) = (1 : ZMod n) := by
      rw [← he1]
      exact e.symm_apply_apply 1
    simpa [he1, hs] using h
  · have h := boundary_invariant_of_affine hA' (1 : ZMod n)
    have hv : e ((v⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
      simp [e, mulUnitAddEquiv]
    have hsymm : e.symm (1 : ZMod n) = (v⁻¹ : (ZMod n)ˣ) := by
      rw [← hv, e.symm_apply_apply]
    simpa [hsymm] using h

end ZModInstantiation


/-!
# Chapter 2. Fourier inversion, Parseval, representation counts and preliminary lemmas

*Source module: `PuncturedIntervalFourier.lean`.*

On `ZMod n` we use the standard additive character
`x ↦ exp(2π i x / n)`.  This chapter builds the finite Fourier calculus used
repeatedly below: orthogonality of characters, the unnormalised Fourier sum
`fourierSum A ξ = ∑_{a ∈ A} stdAddChar (ξ * a)`, Fourier inversion, and
Parseval's identity.  The second half introduces the ordered representation
count `representationCount A B l`, the number of pairs `(a,b) in A × B`
with `a + b = l`, and proves its exact Fourier formula.  At the end of the
chapter we record the formal definition of the sumset property, its
affine-rigidity criterion, and the Fourier symmetry/reflection helpers used
in later chapters.  All sums are finite, so the arguments are elementary
algebra over `ℂ`.
-/


set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

open Finset Complex
open scoped BigOperators

namespace PuncturedIntervalSumsets

variable {n : ℕ} [NeZero n]

/-- The standard additive character has modulus one. -/
@[simp] lemma norm_stdAddChar (x : ZMod n) : ‖ZMod.stdAddChar x‖ = 1 := by
  exact Circle.norm_coe _

/-- Complex conjugation inverts the standard additive character. -/
@[simp] lemma conj_stdAddChar (x : ZMod n) :
    (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv]
  change (starRingEnd ℂ) (ZMod.toCircle x : ℂ) = ((ZMod.toCircle x : ℂ))⁻¹
  rw [← Circle.coe_inv]
  exact (Circle.coe_inv_eq_conj _).symm

/-! Orthogonality: summing a nontrivial additive character over the whole
cyclic group gives `0`, while the trivial character contributes `n`.  This
is the finite-group prototype of all orthogonality identities below. -/

/-- Orthogonality of the standard characters on `ZMod n`. -/
lemma sum_stdAddChar_mul (t : ZMod n) :
    (∑ x : ZMod n, ZMod.stdAddChar (x * t)) = if t = 0 then (n : ℂ) else 0 := by
  simpa only [ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    (AddChar.sum_mulShift (R' := ℂ) t (ZMod.isPrimitive_stdAddChar n))

/-- Unnormalised Fourier transform, using the positive-frequency convention
`χ (x * ξ)`. -/
noncomputable def fourier (f : ZMod n → ℂ) (ξ : ZMod n) : ℂ :=
  ∑ x : ZMod n, f x * ZMod.stdAddChar (x * ξ)

/-- Unnormalised Fourier sum of a finite set. -/
noncomputable def fourierSum (A : Finset (ZMod n)) (ξ : ZMod n) : ℂ :=
  ∑ a ∈ A, ZMod.stdAddChar (a * ξ)

/-- The complex-valued indicator function of a finite set. -/
noncomputable def indicator (A : Finset (ZMod n)) (x : ZMod n) : ℂ :=
  if x ∈ A then 1 else 0

@[simp] lemma fourierSum_zero (A : Finset (ZMod n)) :
    fourierSum A 0 = (A.card : ℂ) := by
  simp [fourierSum]

lemma fourierSum_eq_fourier_indicator (A : Finset (ZMod n)) (ξ : ZMod n) :
    fourierSum A ξ = fourier (indicator A) ξ := by
  simpa [fourierSum, fourier, indicator] using
    (Finset.sum_ite_mem ( univ : Finset (ZMod n)) A
      (fun x => ZMod.stdAddChar (x * ξ)))

lemma fourierSum_compl (A : Finset (ZMod n)) {ξ : ZMod n} (hξ : ξ ≠ 0) :
    fourierSum Aᶜ ξ = -fourierSum A ξ := by
  have h := Finset.sum_add_sum_compl A (fun a : ZMod n => ZMod.stdAddChar (a * ξ))
  have hzero : (∑ a : ZMod n, ZMod.stdAddChar (a * ξ)) = 0 := by
    rw [sum_stdAddChar_mul, if_neg hξ]
  rw [hzero] at h
  exact eq_neg_of_add_eq_zero_right h

lemma fourierSum_image_unitMul (A : Finset (ZMod n)) (v : (ZMod n)ˣ) (ξ : ZMod n) :
    fourierSum (A.image fun a => (v : ZMod n) * a) ξ = fourierSum A ((v : ZMod n) * ξ) := by
  classical
  rw [fourierSum, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro a ha
    congr 1
    ring
  · intro a ha b hb hab
    exact v.isUnit.mul_right_injective hab

lemma unitMul_ne_zero {v : (ZMod n)ˣ} {ξ : ZMod n} (hξ : ξ ≠ 0) :
    (v : ZMod n) * ξ ≠ 0 := by
  intro h
  apply hξ
  exact v.isUnit.mul_right_injective (show (v : ZMod n) * ξ = (v : ZMod n) * 0 by simp [h])

lemma fourierSum_compl_image_unitMul (A : Finset (ZMod n)) (v : (ZMod n)ˣ)
    {ξ : ZMod n} (hξ : ξ ≠ 0) :
    fourierSum ((Aᶜ).image fun a => (v : ZMod n) * a) ξ =
      -fourierSum A ((v : ZMod n) * ξ) := by
  rw [fourierSum_image_unitMul, fourierSum_compl _ (unitMul_ne_zero hξ)]

/-- Expansion of a product of two Fourier transforms. -/
lemma fourier_mul_conj_fourier (f g : ZMod n → ℂ) (ξ : ZMod n) :
    fourier f ξ * (starRingEnd ℂ) (fourier g ξ) =
      ∑ x : ZMod n, ∑ y : ZMod n,
        (f x * (starRingEnd ℂ) (g y)) * ZMod.stdAddChar ((x - y) * ξ) := by
  simp only [fourier, map_sum, map_mul, conj_stdAddChar, Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  calc
    f x * ZMod.stdAddChar (x * ξ) *
        ((starRingEnd ℂ) (g y) * ZMod.stdAddChar (-(y * ξ))) =
        (f x * (starRingEnd ℂ) (g y)) *
          (ZMod.stdAddChar (x * ξ) * ZMod.stdAddChar (-(y * ξ))) := by ring
    _ = (f x * (starRingEnd ℂ) (g y)) *
          ZMod.stdAddChar (x * ξ + -(y * ξ)) := by rw [AddChar.map_add_eq_mul]
    _ = (f x * (starRingEnd ℂ) (g y)) * ZMod.stdAddChar ((x - y) * ξ) := by
      congr 2
      ring

/-- The finite Fourier inner-product identity. -/
lemma sum_fourier_mul_conj_fourier (f g : ZMod n → ℂ) :
    (∑ ξ : ZMod n, fourier f ξ * (starRingEnd ℂ) (fourier g ξ)) =
      (n : ℂ) * ∑ x : ZMod n, f x * (starRingEnd ℂ) (g x) := by
  calc
    (∑ ξ : ZMod n, fourier f ξ * (starRingEnd ℂ) (fourier g ξ)) =
        ∑ ξ : ZMod n, ∑ x : ZMod n, ∑ y : ZMod n,
          (f x * (starRingEnd ℂ) (g y)) * ZMod.stdAddChar ((x - y) * ξ) := by
      apply Finset.sum_congr rfl
      intro ξ hξ
      exact fourier_mul_conj_fourier f g ξ
    _ = ∑ x : ZMod n, ∑ y : ZMod n, ∑ ξ : ZMod n,
          (f x * (starRingEnd ℂ) (g y)) * ZMod.stdAddChar ((x - y) * ξ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
    _ = ∑ x : ZMod n, ∑ y : ZMod n,
          (f x * (starRingEnd ℂ) (g y)) *
            ∑ ξ : ZMod n, ZMod.stdAddChar (ξ * (x - y)) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ξ hξ
      congr 2
      ring
    _ = (n : ℂ) * ∑ x : ZMod n, f x * (starRingEnd ℂ) (g x) := by
      simp [sum_stdAddChar_mul, sub_eq_zero, Finset.mul_sum, mul_comm]

/-! Parseval's identity in norm-square form.  Expanding `‖fourier f ξ‖²`,
swapping the finite sums, and applying character orthogonality yields the
equality. -/

/-- Parseval's identity, with `Complex.normSq` (a real-valued sum). -/
lemma parseval_normSq (f : ZMod n → ℂ) :
    (∑ ξ : ZMod n, Complex.normSq (fourier f ξ)) =
      n * ∑ x : ZMod n, Complex.normSq (f x) := by
  have h := sum_fourier_mul_conj_fourier f f
  have h' : ((∑ ξ : ZMod n, Complex.normSq (fourier f ξ) : ℝ) : ℂ) =
      (((n * ∑ x : ZMod n, Complex.normSq (f x) : ℝ)) : ℂ) := by
    push_cast
    simpa only [Complex.mul_conj] using h
  exact Complex.ofReal_injective h'

/-- Parseval's identity in the usual squared-norm notation. -/
lemma parseval (f : ZMod n → ℂ) :
    (∑ ξ : ZMod n, ‖fourier f ξ‖ ^ 2) = n * ∑ x : ZMod n, ‖f x‖ ^ 2 := by
  simpa only [Complex.normSq_eq_norm_sq] using parseval_normSq f

/-- Parseval for the unnormalised Fourier sum of a finite set. -/
lemma parseval_fourierSum_normSq (A : Finset (ZMod n)) :
    (∑ ξ : ZMod n, Complex.normSq (fourierSum A ξ)) = n * A.card := by
  rw [show (∑ ξ : ZMod n, Complex.normSq (fourierSum A ξ)) =
      ∑ ξ : ZMod n, Complex.normSq (fourier (indicator A) ξ) by
    apply Finset.sum_congr rfl
    intro ξ hξ
    rw [fourierSum_eq_fourier_indicator]]
  rw [parseval_normSq]
  congr 1
  simp [indicator]

/-- Parseval for a finite set in squared-norm notation. -/
lemma parseval_fourierSum (A : Finset (ZMod n)) :
    (∑ ξ : ZMod n, ‖fourierSum A ξ‖ ^ 2) = n * A.card := by
  simpa only [Complex.normSq_eq_norm_sq] using parseval_fourierSum_normSq A

end PuncturedIntervalSumsets

namespace PuncturedIntervalSumsets

variable {n : ℕ} [NeZero n]

/-- Fourier inversion, before dividing by the group order. -/
lemma fourier_inversion_mul (f : ZMod n → ℂ) (x : ZMod n) :
    (n : ℂ) * f x = ∑ ξ : ZMod n, fourier f ξ * ZMod.stdAddChar (-(x * ξ)) := by
  calc
    (n : ℂ) * f x = ∑ y : ZMod n,
        f y * ∑ ξ : ZMod n, ZMod.stdAddChar (ξ * (y - x)) := by
      simp [sum_stdAddChar_mul, sub_eq_zero, mul_comm]
    _ = ∑ y : ZMod n, ∑ ξ : ZMod n,
        f y * ZMod.stdAddChar (ξ * (y - x)) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum]
    _ = ∑ ξ : ZMod n, ∑ y : ZMod n,
        f y * ZMod.stdAddChar (ξ * (y - x)) := by
      rw [Finset.sum_comm]
    _ = ∑ ξ : ZMod n, fourier f ξ * ZMod.stdAddChar (-(x * ξ)) := by
      apply Finset.sum_congr rfl
      intro ξ hξ
      rw [fourier, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y hy
      rw [show ξ * (y - x) = y * ξ + -(x * ξ) by ring, AddChar.map_add_eq_mul]
      ring

/-- Fourier inversion in normalized form. -/
lemma fourier_inversion (f : ZMod n → ℂ) (x : ZMod n) :
    f x = (n : ℂ)⁻¹ * ∑ ξ : ZMod n, fourier f ξ * ZMod.stdAddChar (-(x * ξ)) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  apply (mul_left_cancel₀ hn)
  rw [fourier_inversion_mul]
  field_simp

/-- The number of ordered representations of `l` as `a + b`. -/
def representationCount (A B : Finset (ZMod n)) (l : ZMod n) : ℕ :=
  ((A ×ˢ B).filter fun p => p.1 + p.2 = l).card

/-- The complex-valued ordered representation function. -/
noncomputable def representation (A B : Finset (ZMod n)) (l : ZMod n) : ℂ :=
  ∑ a ∈ A, ∑ b ∈ B, if a + b = l then 1 else 0

@[simp] lemma representation_eq_cast_count (A B : Finset (ZMod n)) (l : ZMod n) :
    representation A B l = (representationCount A B l : ℂ) := by
  classical
  unfold representation representationCount
  rw [Finset.card_filter]
  push_cast
  exact (Finset.sum_product' A B
    (fun a b => if a + b = l then (1 : ℂ) else 0)).symm

lemma mem_sumset_iff_representationCount_pos {A B : Finset (ZMod n)} {l : ZMod n} :
    l ∈ sumset A B ↔ 0 < representationCount A B l := by
  classical
  rw [mem_sumset]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [representationCount, Finset.card_pos]
    exact ⟨(a, b), by simp [ha, hb]⟩
  · intro h
    rw [representationCount, Finset.card_pos] at h
    rcases h with ⟨⟨a, b⟩, hab⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hab
    exact ⟨a, hab.1.1, b, hab.1.2, hab.2⟩

lemma fourierSum_mul_fourierSum_mul_char (A B : Finset (ZMod n)) (ξ l : ZMod n) :
    fourierSum A ξ * fourierSum B ξ * ZMod.stdAddChar (-(l * ξ)) =
      ∑ a ∈ A, ∑ b ∈ B, ZMod.stdAddChar (ξ * (a + b - l)) := by
  classical
  unfold fourierSum
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-! Fourier inversion turns the convolution of `1_A` and `1_B` into the
product of their Fourier sums.  This is the formula behind the exact
representation-count expansion of Chapters 3 and 4. -/

/-- The exact finite Fourier formula for ordered representation counts. -/
lemma representation_fourier (A B : Finset (ZMod n)) (l : ZMod n) :
    (n : ℂ) * representation A B l =
      ∑ ξ : ZMod n,
        fourierSum A ξ * fourierSum B ξ * ZMod.stdAddChar (-(l * ξ)) := by
  classical
  calc
    (n : ℂ) * representation A B l =
        ∑ a ∈ A, ∑ b ∈ B, (n : ℂ) * (if a + b = l then (1 : ℂ) else 0) := by
      unfold representation
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ ξ : ZMod n,
          ZMod.stdAddChar (ξ * (a + b - l)) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [sum_stdAddChar_mul]
      simp only [sub_eq_zero]
      by_cases h : a + b = l <;> simp [h]
    _ = ∑ a ∈ A, ∑ ξ : ZMod n, ∑ b ∈ B,
          ZMod.stdAddChar (ξ * (a + b - l)) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ ξ : ZMod n, ∑ a ∈ A, ∑ b ∈ B,
          ZMod.stdAddChar (ξ * (a + b - l)) := by
      rw [Finset.sum_comm]
    _ = ∑ ξ : ZMod n,
        fourierSum A ξ * fourierSum B ξ * ZMod.stdAddChar (-(l * ξ)) := by
      apply Finset.sum_congr rfl
      intro ξ hξ
      exact (fourierSum_mul_fourierSum_mul_char A B ξ l).symm

/-! ## Sumset property and its affine-rigidity criterion -/

/-- The exact sumset property from the paper, expressed through its missing elements. -/
def IsSumsetProperty {k : ℕ} [NeZero (2 * k)] (A : Finset (ZMod (2 * k))) : Prop :=
  ∀ (v : (ZMod (2 * k))ˣ) (u : ZMod (2 * k)),
    u ∉ sumset A ((univ \ A).image (ZModInstantiation.mulUnitAddEquiv v)) ↔
      (v = -1 ∧ u = 0)

lemma isSumsetProperty_of_affine_rigid {k : ℕ} [NeZero (2 * k)]
    {A : Finset (ZMod (2 * k))}
    (hrig : ∀ (v : (ZMod (2 * k))ˣ) (u : ZMod (2 * k)),
      A.image (fun x => (v : ZMod (2 * k)) * x + u) = A → v = 1 ∧ u = 0) :
    IsSumsetProperty A := by
  intro v u
  constructor
  · intro hmiss
    have hstab := (missing_iff_affine_stabilizer A (univ \ A) rfl
      (ZModInstantiation.mulUnitAddEquiv v) u).mp hmiss
    have hstab' : A.image (fun x => ((-v : (ZMod (2 * k))ˣ) : ZMod (2 * k)) * x + u) = A := by
      simpa [ZModInstantiation.mulUnitAddEquiv, sub_eq_add_neg, add_comm] using hstab
    have h := hrig (-v) u hstab'
    have hv : v = -1 := by
      have h' := congrArg (fun w : (ZMod (2 * k))ˣ => -w) h.1
      simpa using h'
    exact ⟨hv, h.2⟩
  · rintro ⟨rfl, rfl⟩
    intro hmem
    rw [mem_sumset] at hmem
    rcases hmem with ⟨a, ha, b, hb, hab⟩
    rcases mem_image.mp hb with ⟨c, hc, rfl⟩
    have hcA : c ∉ A := (mem_sdiff.mp hc).2
    have he : ZModInstantiation.mulUnitAddEquiv (-1 : (ZMod (2 * k))ˣ) c = -c := by
      simp [ZModInstantiation.mulUnitAddEquiv]
    rw [he] at hab
    have hac : a = c := by linear_combination hab
    subst c
    exact hcA ha

/-! ## Fourier symmetry and phase helpers -/

lemma repair_fourierSum_neg {n : ℕ} [NeZero n]
    (A : Finset (ZMod n)) (ξ : ZMod n) :
    fourierSum A (-ξ) = (starRingEnd ℂ) (fourierSum A ξ) := by
  simp only [fourierSum, map_sum, mul_neg, conj_stdAddChar]

lemma repair_norm_fourierSum_neg {n : ℕ} [NeZero n]
    (A : Finset (ZMod n)) (ξ : ZMod n) :
    ‖fourierSum A (-ξ)‖ = ‖fourierSum A ξ‖ := by
  rw [repair_fourierSum_neg]
  exact Complex.norm_conj _

lemma repair_fourierSum_affine {n : ℕ} [NeZero n]
    (A : Finset (ZMod n)) (v : (ZMod n)ˣ) (u ξ : ZMod n) :
    fourierSum (A.image fun x => (v : ZMod n) * x + u) ξ =
      ZMod.stdAddChar (u * ξ) * fourierSum A ((v : ZMod n) * ξ) := by
  classical
  rw [fourierSum, Finset.sum_image]
  · simp only [add_mul, AddChar.map_add_eq_mul]
    rw [fourierSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [mul_comm]
    congr 1
    congr 1
    ring
  · intro a ha b hb hab
    exact v.isUnit.mul_right_injective (add_right_cancel hab)

lemma repair_stdAddChar_pow {n : ℕ} [NeZero n] (x : ZMod n) :
    ZMod.stdAddChar x ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp [nsmul_eq_mul]

lemma repair_im_zero_of_conj_eq (z : ℂ)
    (hz : (starRingEnd ℂ) z = z) : z.im = 0 := by
  have hi := congrArg Complex.im hz
  simp only [Complex.conj_im] at hi
  linarith

/-! ## Reflection-image helper -/

lemma image_reflection_eq_of_mem_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (u : G) (h : ∀ x, u - x ∈ A ↔ x ∈ A) :
    A.image (fun x => u - x) = A := by
  classical
  ext x
  rw [mem_image]
  have hR : u - (u - x) = x := by abel
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h y).mpr hy
  · intro hx
    refine ⟨u - x, ?_, hR⟩
    have h' := h (u - x)
    rw [hR] at h'
    exact h'.mp hx

end PuncturedIntervalSumsets


/-!
# Chapter 3. The Fourier modulus defect and the exact sum-of-squares criterion

*Source module: `PuncturedIntervalSpectral.lean`.*

For a half-density set `A` and a unit `v`, let `dilatedCompl A v` be the
image of the complement of `A` under multiplication by `v`.  Expanding the
ordered representation count gives the exact identity

  r_{A + v·comp A}(λ) = (1/4k) ∑_{ξ≠0} |S_A(ξ) - conj(S_A(vξ)) ζ^{ξλ}|².

Dropping the phase yields a lower bound in terms of the modulus defect
`Δ_v(A) = ∑_{ξ≠0} (|S_A(ξ)| - |S_A(vξ)|)²`.  Consequently, if `Δ_v(A) > 0`
then every residue has a representation and the sumset is the whole group.
This chapter proves that implication and isolates the spectral quantities
used again in the additive-energy chapter.
-/


set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

open Finset Complex
open scoped BigOperators

namespace PuncturedIntervalSumsets

variable {n : ℕ} [NeZero n]

/-- The complement of `A`, dilated by a unit. -/
def dilatedCompl (A : Finset (ZMod n)) (v : (ZMod n)ˣ) : Finset (ZMod n) :=
  (Aᶜ).image fun a => (v : ZMod n) * a

@[simp] lemma fourierSum_dilatedCompl (A : Finset (ZMod n)) (v : (ZMod n)ˣ)
    {ξ : ZMod n} (hξ : ξ ≠ 0) :
    fourierSum (dilatedCompl A v) ξ = -fourierSum A ((v : ZMod n) * ξ) := by
  exact fourierSum_compl_image_unitMul A v hξ

/-- Nonzero frequency sums are invariant under multiplication by a unit. -/
lemma sum_nonzero_unitMul (v : (ZMod n)ˣ) {M : Type*} [AddCommMonoid M]
    (f : ZMod n → M) :
    (∑ ξ ∈ univ.erase 0, f ((v : ZMod n) * ξ)) = ∑ ξ ∈ univ.erase 0, f ξ := by
  classical
  apply Finset.sum_equiv v.mulLeft
  · intro i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Units.mulLeft_apply]
    constructor
    · intro hi h
      apply hi
      exact v.isUnit.mul_right_injective
        (show (v : ZMod n) * i = (v : ZMod n) * 0 by simpa using h)
    · intro h hi
      apply h
      simp [hi]
  · intro i hi
    rfl

/-- Away from frequency zero, Parseval for a half-density set leaves exactly
the square of its cardinality. -/
lemma parseval_nonzero_half (A : Finset (ZMod n)) (hn : n = 2 * A.card) :
    (∑ ξ ∈ univ.erase 0, Complex.normSq (fourierSum A ξ)) = (A.card : ℝ) ^ 2 := by
  classical
  have h := Finset.sum_erase_add (univ : Finset (ZMod n))
    (fun ξ => Complex.normSq (fourierSum A ξ)) (Finset.mem_univ 0)
  rw [parseval_fourierSum_normSq] at h
  simp only [fourierSum_zero, Complex.normSq_natCast] at h
  have hn' : (n : ℝ) = 2 * (A.card : ℝ) := by exact_mod_cast hn
  rw [hn'] at h
  nlinarith

lemma card_dilatedCompl_half (A : Finset (ZMod n)) (v : (ZMod n)ˣ)
    (hn : n = 2 * A.card) : (dilatedCompl A v).card = A.card := by
  classical
  rw [dilatedCompl, Finset.card_image_of_injective _ v.isUnit.mul_right_injective,
    Finset.card_compl, ZMod.card]
  omega

/-- Remove the zero frequency from the representation formula for a
half-density set and its unit-dilated complement. -/
lemma representation_dilatedCompl_expansion (A : Finset (ZMod n)) (v : (ZMod n)ˣ)
    (hn : n = 2 * A.card) (l : ZMod n) :
    (n : ℂ) * representation A (dilatedCompl A v) l =
      (A.card : ℂ) ^ 2 - ∑ ξ ∈ univ.erase 0,
        fourierSum A ξ * fourierSum A ((v : ZMod n) * ξ) *
          ZMod.stdAddChar (-(l * ξ)) := by
  classical
  let B := dilatedCompl A v
  let F : ZMod n → ℂ := fun ξ =>
    fourierSum A ξ * fourierSum B ξ * ZMod.stdAddChar (-(l * ξ))
  let Q : ZMod n → ℂ := fun ξ =>
    fourierSum A ξ * fourierSum A ((v : ZMod n) * ξ) *
      ZMod.stdAddChar (-(l * ξ))
  have hnonzero : (∑ ξ ∈ univ.erase 0, F ξ) = -∑ ξ ∈ univ.erase 0, Q ξ := by
    calc
      (∑ ξ ∈ univ.erase 0, F ξ) = ∑ ξ ∈ univ.erase 0, -Q ξ := by
        apply Finset.sum_congr rfl
        intro ξ hξ
        have hξ0 : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
        dsimp [F, Q, B]
        rw [fourierSum_dilatedCompl A v hξ0]
        ring
      _ = -∑ ξ ∈ univ.erase 0, Q ξ := by rw [Finset.sum_neg_distrib]
  have hzero : F 0 = (A.card : ℂ) ^ 2 := by
    dsimp [F, B]
    simp [card_dilatedCompl_half A v hn, pow_two]
  have hdecomp := Finset.sum_erase_add (univ : Finset (ZMod n)) F (Finset.mem_univ 0)
  calc
    (n : ℂ) * representation A (dilatedCompl A v) l = ∑ ξ : ZMod n, F ξ := by
      exact representation_fourier A (dilatedCompl A v) l
    _ = (∑ ξ ∈ univ.erase 0, F ξ) + F 0 := hdecomp.symm
    _ = -(∑ ξ ∈ univ.erase 0, Q ξ) + (A.card : ℂ) ^ 2 := by rw [hnonzero, hzero]
    _ = (A.card : ℂ) ^ 2 - ∑ ξ ∈ univ.erase 0, Q ξ := by ring

/-- Expanding one summand of the exact square identity. -/
lemma normSq_sub_conj_mul_char (z w : ℂ) (l ξ : ZMod n) :
    Complex.normSq (z - (starRingEnd ℂ) w * ZMod.stdAddChar (l * ξ)) =
      Complex.normSq z + Complex.normSq w -
        2 * (z * w * ZMod.stdAddChar (-(l * ξ))).re := by
  have hc : Complex.normSq (ZMod.stdAddChar (l * ξ)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_stdAddChar]
    norm_num
  rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_conj, hc]
  simp only [map_mul, conj_conj, conj_stdAddChar]
  ring_nf

/-! The exact sum-of-squares identity for a half-density set.  Starting from
`representation_dilatedCompl_expansion`, the `k/2` term is rewritten using
Parseval; expanding the complex square produces
`|S_A(ξ)|² + |S_A(vξ)|² - 2 Re(S_A(ξ) conj(S_A(vξ)) ζ^{-ξλ})`, which is
exactly the squared modulus on the right-hand side. -/

/-- The exact sum-of-squares representation identity for a half-density set
and a unit-dilated complement. -/
lemma representation_dilatedCompl_eq_normSq_sum (A : Finset (ZMod n)) (v : (ZMod n)ˣ)
    (hn : n = 2 * A.card) (l : ZMod n) :
    (representationCount A (dilatedCompl A v) l : ℝ) =
      (∑ ξ ∈ univ.erase 0, Complex.normSq
        (fourierSum A ξ - (starRingEnd ℂ) (fourierSum A ((v : ZMod n) * ξ)) *
          ZMod.stdAddChar (l * ξ))) / (2 * (n : ℝ)) := by
  classical
  let Q : ZMod n → ℂ := fun ξ =>
    fourierSum A ξ * fourierSum A ((v : ZMod n) * ξ) *
      ZMod.stdAddChar (-(l * ξ))
  have hrep := representation_dilatedCompl_expansion A v hn l
  change (n : ℂ) * representation A (dilatedCompl A v) l =
    (A.card : ℂ) ^ 2 - ∑ ξ ∈ univ.erase 0, Q ξ at hrep
  have hre := congrArg Complex.re hrep
  have hre' : (n : ℝ) * (representationCount A (dilatedCompl A v) l : ℝ) =
      (A.card : ℝ) ^ 2 - (∑ ξ ∈ univ.erase 0, Q ξ).re := by
    simpa [representation_eq_cast_count, Complex.re_sum, pow_two] using hre
  have hsq : (∑ ξ ∈ univ.erase 0, Complex.normSq
        (fourierSum A ξ - (starRingEnd ℂ) (fourierSum A ((v : ZMod n) * ξ)) *
          ZMod.stdAddChar (l * ξ))) =
      (∑ ξ ∈ univ.erase 0, Complex.normSq (fourierSum A ξ)) +
        (∑ ξ ∈ univ.erase 0, Complex.normSq (fourierSum A ((v : ZMod n) * ξ))) -
        2 * (∑ ξ ∈ univ.erase 0, Q ξ).re := by
    calc
      (∑ ξ ∈ univ.erase 0, Complex.normSq
          (fourierSum A ξ - (starRingEnd ℂ) (fourierSum A ((v : ZMod n) * ξ)) *
            ZMod.stdAddChar (l * ξ))) =
          ∑ ξ ∈ univ.erase 0, (Complex.normSq (fourierSum A ξ) +
            Complex.normSq (fourierSum A ((v : ZMod n) * ξ)) - 2 * (Q ξ).re) := by
        apply Finset.sum_congr rfl
        intro ξ hξ
        simpa [Q] using
          (normSq_sub_conj_mul_char (fourierSum A ξ)
            (fourierSum A ((v : ZMod n) * ξ)) l ξ)
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [← Finset.mul_sum, ← Complex.re_sum]
  have henergyA := parseval_nonzero_half A hn
  have henergyV : (∑ ξ ∈ univ.erase 0,
      Complex.normSq (fourierSum A ((v : ZMod n) * ξ))) = (A.card : ℝ) ^ 2 := by
    rw [sum_nonzero_unitMul v (fun ξ => Complex.normSq (fourierSum A ξ))]
    exact parseval_nonzero_half A hn
  rw [henergyA, henergyV] at hsq
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (NeZero.pos n)
  rw [eq_div_iff (by positivity : (2 * (n : ℝ)) ≠ 0)]
  nlinarith [hre', hsq]

/-- The Fourier-modulus defect over nonzero frequencies. -/
noncomputable def modulusDefect (A : Finset (ZMod n)) (v : (ZMod n)ˣ) : ℝ :=
  ∑ ξ ∈ univ.erase 0,
    (‖fourierSum A ξ‖ - ‖fourierSum A ((v : ZMod n) * ξ)‖) ^ 2

lemma sq_norm_sub_norm_le_normSq_sub_conj_mul_char (z w : ℂ) (l ξ : ZMod n) :
    (‖z‖ - ‖w‖) ^ 2 ≤ Complex.normSq
      (z - (starRingEnd ℂ) w * ZMod.stdAddChar (l * ξ)) := by
  rw [Complex.normSq_eq_norm_sq]
  apply sq_le_sq.mpr
  have h := abs_norm_sub_norm_le z
    ((starRingEnd ℂ) w * ZMod.stdAddChar (l * ξ))
  have hnorm : ‖(starRingEnd ℂ) w * ZMod.stdAddChar (l * ξ)‖ = ‖w‖ := by
    simp
  simpa only [hnorm, abs_norm] using h

lemma modulusDefect_le_normSq_sum (A : Finset (ZMod n)) (v : (ZMod n)ˣ) (l : ZMod n) :
    modulusDefect A v ≤ ∑ ξ ∈ univ.erase 0, Complex.normSq
      (fourierSum A ξ - (starRingEnd ℂ) (fourierSum A ((v : ZMod n) * ξ)) *
        ZMod.stdAddChar (l * ξ)) := by
  apply Finset.sum_le_sum
  intro ξ hξ
  exact sq_norm_sub_norm_le_normSq_sub_conj_mul_char _ _ l ξ

lemma modulusDefect_div_le_representationCount (A : Finset (ZMod n)) (v : (ZMod n)ˣ)
    (hn : n = 2 * A.card) (l : ZMod n) :
    modulusDefect A v / (2 * (n : ℝ)) ≤
      (representationCount A (dilatedCompl A v) l : ℝ) := by
  rw [representation_dilatedCompl_eq_normSq_sum A v hn l]
  exact div_le_div_of_nonneg_right (modulusDefect_le_normSq_sum A v l) (by positivity)

lemma representationCount_pos_of_modulusDefect_pos (A : Finset (ZMod n)) (v : (ZMod n)ˣ)
    (hn : n = 2 * A.card) (hdef : 0 < modulusDefect A v) (l : ZMod n) :
    0 < representationCount A (dilatedCompl A v) l := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (NeZero.pos n)
  have hdiv : 0 < modulusDefect A v / (2 * (n : ℝ)) := div_pos hdef (by positivity)
  have hreal : 0 < (representationCount A (dilatedCompl A v) l : ℝ) :=
    hdiv.trans_le (modulusDefect_div_le_representationCount A v hn l)
  exact_mod_cast hreal

/-! **Positive modulus defect implies a full sumset.**  The lower bound
`modulusDefect_div_le_representationCount` shows every representation count
is at least `Δ_v(A)/(4k) > 0`, hence every residue lies in the sumset. -/

/-- A positive Fourier-modulus defect forces every ordered representation
count to be positive, and hence forces the sumset to be the whole group. -/
lemma sumset_dilatedCompl_eq_univ_of_modulusDefect_pos
    (A : Finset (ZMod n)) (v : (ZMod n)ˣ) (hn : n = 2 * A.card)
    (hdef : 0 < modulusDefect A v) : sumset A (dilatedCompl A v) = univ := by
  classical
  ext l
  simp only [Finset.mem_univ, iff_true]
  exact mem_sumset_iff_representationCount_pos.mpr
    (representationCount_pos_of_modulusDefect_pos A v hn hdef l)

end PuncturedIntervalSumsets


/-!
# Chapter 4. A finite-gcd criterion for Fourier support

*Source module: `PuncturedIntervalGcd.lean`.*

The `v = -1` branch of the exact Fourier criterion uses the gcd of the group
order with all nonzero Fourier support frequencies.  This chapter proves the
elementary number-theoretic lemma behind that criterion: for a finite family
containing `n`, the gcd is `1` exactly when no nonzero `ℓ < n` is divisible
by all members up to a factor of `n`.  The proof uses a bounded Bézout
identity for `Finset.gcd`.
-/


open Finset
open scoped BigOperators

namespace PuncturedIntervalSumsets

/-- Casting a finite natural-number gcd to the integers commutes with the
integer `Finset.gcd`. -/
lemma cast_finset_gcd_nat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    ((s.gcd f : ℕ) : ℤ) = s.gcd (fun a => (f a : ℤ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.gcd_insert, Finset.gcd_insert]
      change ((Nat.gcd (f a) (s.gcd f) : ℕ) : ℤ) = _
      calc
        ((Nat.gcd (f a) (s.gcd f) : ℕ) : ℤ) =
            ((Int.gcd (f a : ℤ) ((s.gcd f : ℕ) : ℤ) : ℕ) : ℤ) := by
              rw [Int.gcd_natCast_natCast]
        _ = GCDMonoid.gcd (f a : ℤ) ((s.gcd f : ℕ) : ℤ) := Int.coe_gcd _ _
        _ = _ := by rw [ih]

/-- If a finite gcd containing `n` is not one, `n / gcd` is a positive
bounded witness to all the associated divisibility conditions. -/
lemma exists_pos_lt_of_finset_gcd_ne_one {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) {n : ℕ} (hnpos : 0 < n)
    (hn : ∃ a ∈ s, f a = n) (hg : s.gcd f ≠ 1) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ℓ < n ∧ ∀ a ∈ s, n ∣ f a * ℓ := by
  classical
  let g := s.gcd f
  have hgn : g ∣ n := by
    obtain ⟨a, ha, hfa⟩ := hn
    rw [← hfa]
    exact Finset.gcd_dvd ha
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hgn
    omega
  have hg1 : 1 < g := by
    have : g ≠ 1 := hg
    omega
  let ℓ := n / g
  have hgnle : g ≤ n := Nat.le_of_dvd hnpos hgn
  have hℓpos : 0 < ℓ := Nat.div_pos hgnle (Nat.pos_of_ne_zero hg0)
  have hℓn : ℓ < n := Nat.div_lt_self hnpos hg1
  have hall : ∀ a ∈ s, n ∣ f a * ℓ := by
    intro a ha
    have hga : g ∣ f a := Finset.gcd_dvd ha
    obtain ⟨b, hb⟩ := hga
    obtain ⟨c, hc⟩ := hgn
    have hdiv : n / g = c := by
      apply Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hg0)
      rw [hc]
      ring
    rw [show ℓ = c from hdiv, hb, hc]
    exact ⟨b, by ring⟩
  exact ⟨ℓ, hℓpos, hℓn, hall⟩

/-! **The finite-gcd criterion.**  If the gcd of a family containing `n` is
not `1`, then `ℓ = n/g` is a positive solution of all divisibility
conditions.  Conversely a bounded Bézout relation shows that a nonzero
solution forces the gcd to exceed `1`. -/

/-- Bézout's lemma for a finite set, in the bounded form needed for
`ZMod.val`: the gcd is one exactly when the common divisibility conditions
have no nonzero solution below `n`. -/
lemma finset_gcd_eq_one_iff_dvd_mul_of_lt {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) {n : ℕ} (hnpos : 0 < n)
    (hn : ∃ a ∈ s, f a = n) :
    s.gcd f = 1 ↔ ∀ ℓ : ℕ, ℓ < n → (∀ a ∈ s, n ∣ f a * ℓ) → ℓ = 0 := by
  classical
  constructor
  · intro hg ℓ hℓn hℓ
    obtain ⟨g, hgcd⟩ := Finset.gcd_eq_sum_mul s (fun a => (f a : ℤ))
    have hOne : (1 : ℤ) = ∑ a ∈ s, (f a : ℤ) * g a := by
      rw [← hgcd, ← cast_finset_gcd_nat, hg]
      simp
    have hnℓZ : (n : ℤ) ∣ (ℓ : ℤ) := by
      have hℓZ : ∀ a ∈ s, (n : ℤ) ∣ (f a : ℤ) * (ℓ : ℤ) := by
        intro a ha
        exact_mod_cast hℓ a ha
      have hd : (n : ℤ) ∣ (1 : ℤ) * (ℓ : ℤ) := by
        rw [hOne, Finset.sum_mul]
        apply Finset.dvd_sum
        intro a ha
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          dvd_mul_of_dvd_right (hℓZ a ha) (g a)
      simpa using hd
    have hnℓ : n ∣ ℓ := by exact_mod_cast hnℓZ
    by_contra hℓ0
    have hpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
    have := Nat.le_of_dvd hpos hnℓ
    omega
  · intro H
    by_contra hg
    obtain ⟨ℓ, hℓpos, hℓn, hall⟩ :=
      exists_pos_lt_of_finset_gcd_ne_one s f hnpos hn hg
    have := H ℓ hℓn hall
    omega

end PuncturedIntervalSumsets


/-!
# Chapter 5. Exact Fourier criterion: the v = -1 and v = +1 branches

*Source module: `PuncturedIntervalExactCriterion.lean`.*

The exact sum-of-squares identity of Chapter 3 is specialised to the two
multipliers where the modulus defect vanishes identically.  For `v = -1`,

  r_{A - comp A}(λ) = (1/k) ∑_{ξ≠0} |S_A(ξ)|² sin²(π ξ λ/(2k)),

and `A - comp A = G \ {0}` exactly when the gcd of `{n} ∪ supp(S_A)` is `1`;
in particular `S_A(1) ≠ 0` suffices.  For `v = +1`, a residue `λ` is missing
from `A + comp A` exactly when every `S_A(ξ) e^{-π i ξ λ/(2k)}` is real.
The definitions `fourierFrequencyData`, `fourierGcd` and `fourierPhase`
isolate the two computations.
-/


open Finset Complex
open scoped BigOperators

set_option linter.style.haveILetI false

namespace PuncturedIntervalSumsets

variable {n : ℕ} [NeZero n]

lemma zmod_mul_eq_zero_iff_dvd_val_mul_val (x y : ZMod n) :
    x * y = 0 ↔ n ∣ x.val * y.val := by
  conv_lhs =>
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_mul]
  exact ZMod.natCast_eq_zero_iff _ _

lemma normSq_sub_neg_one (A : Finset (ZMod n)) (ξ l : ZMod n) :
    Complex.normSq (fourierSum A ξ -
      (starRingEnd ℂ) (fourierSum A (((-1 : (ZMod n)ˣ) : ZMod n) * ξ)) *
        ZMod.stdAddChar (l * ξ)) =
      Complex.normSq (fourierSum A ξ) *
        Complex.normSq (1 - ZMod.stdAddChar (l * ξ)) := by
  simp only [Units.val_neg, Units.val_one, neg_one_mul, repair_fourierSum_neg,
    conj_conj]
  rw [show fourierSum A ξ - fourierSum A ξ * ZMod.stdAddChar (l * ξ) =
    fourierSum A ξ * (1 - ZMod.stdAddChar (l * ξ)) by ring]
  exact Complex.normSq_mul _ _

end PuncturedIntervalSumsets

namespace PuncturedIntervalSumsets

variable {n : ℕ} [NeZero n]

lemma representationCount_neg_one_eq_zero_iff
    (A : Finset (ZMod n)) (hn : n = 2 * A.card) (l : ZMod n) :
    representationCount A (dilatedCompl A (-1)) l = 0 ↔
      ∀ ξ ∈ univ.erase 0, fourierSum A ξ ≠ 0 → n ∣ ξ.val * l.val := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (NeZero.pos n)
  have hnR : (2 * (n : ℝ)) ≠ 0 := by positivity
  constructor
  · intro h
    have hreal : (representationCount A (dilatedCompl A (-1)) l : ℝ) = 0 := by
      exact_mod_cast h
    rw [representation_dilatedCompl_eq_normSq_sum A (-1) hn l] at hreal
    have hsum : (∑ ξ ∈ univ.erase 0, Complex.normSq
        (fourierSum A ξ - (starRingEnd ℂ)
          (fourierSum A (((-1 : (ZMod n)ˣ) : ZMod n) * ξ)) *
            ZMod.stdAddChar (l * ξ))) = 0 := by
      have hh := (div_eq_iff hnR).mp hreal
      simpa using hh
    have hnonneg : ∀ ξ ∈ univ.erase 0, 0 ≤ Complex.normSq
        (fourierSum A ξ - (starRingEnd ℂ)
          (fourierSum A (((-1 : (ZMod n)ˣ) : ZMod n) * ξ)) *
            ZMod.stdAddChar (l * ξ)) := by
      intro ξ hξ
      exact Complex.normSq_nonneg _
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
    intro ξ hξ hF
    have hterm := hterms ξ hξ
    rw [normSq_sub_neg_one] at hterm
    rcases mul_eq_zero.mp hterm with hF0 | hchar
    · exact (hF (Complex.normSq_eq_zero.mp hF0)).elim
    · have hsub : (1 : ℂ) - ZMod.stdAddChar (l * ξ) = 0 :=
        Complex.normSq_eq_zero.mp hchar
      have hchar1 : ZMod.stdAddChar (l * ξ) = 1 := (sub_eq_zero.mp hsub).symm
      have hmul : l * ξ = 0 := by
        apply ZMod.injective_stdAddChar
        rw [hchar1, AddChar.map_zero_eq_one]
      simpa [Nat.mul_comm] using (zmod_mul_eq_zero_iff_dvd_val_mul_val l ξ).mp hmul
  · intro h
    have hreal : (representationCount A (dilatedCompl A (-1)) l : ℝ) = 0 := by
      rw [representation_dilatedCompl_eq_normSq_sum A (-1) hn l]
      apply (div_eq_iff hnR).mpr
      simp only [zero_mul]
      apply Finset.sum_eq_zero
      intro ξ hξ
      rw [normSq_sub_neg_one]
      by_cases hF : fourierSum A ξ = 0
      · simp [hF]
      · have hd := h ξ hξ hF
        have hmul : l * ξ = 0 :=
          (zmod_mul_eq_zero_iff_dvd_val_mul_val l ξ).mpr (by
            simpa [Nat.mul_comm] using hd)
        have hchar : ZMod.stdAddChar (l * ξ) = 1 := by
          rw [hmul, AddChar.map_zero_eq_one]
        rw [hchar]
        simp
    exact_mod_cast hreal

end PuncturedIntervalSumsets

namespace PuncturedIntervalSumsets

variable {n : ℕ} [NeZero n]

lemma stdAddChar_mul_val (x y : ZMod n) :
    ZMod.stdAddChar (x * y) = Complex.exp
      (((2 * Real.pi * (x.val * y.val : ℕ) / n : ℝ) : ℂ) * Complex.I) := by
  have h := ZMod.stdAddChar_coe (N := n) ((x.val * y.val : ℕ) : ℤ)
  have hxy : x * y = (((x.val * y.val : ℕ) : ℤ) : ZMod n) := by
    calc
      x * y = ((x.val * y.val : ℕ) : ZMod n) := by
        conv_lhs =>
          rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
        rw [Nat.cast_mul]
      _ = (((x.val * y.val : ℕ) : ℤ) : ZMod n) := by norm_cast
  rw [hxy]
  convert h using 1
  push_cast
  ring_nf

lemma normSq_one_sub_stdAddChar_mul (x y : ZMod n) :
    Complex.normSq (1 - ZMod.stdAddChar (x * y)) =
      4 * Real.sin (Real.pi * (x.val * y.val : ℕ) / n) ^ 2 := by
  rw [stdAddChar_mul_val]
  let θ : ℝ := 2 * Real.pi * (x.val * y.val : ℕ) / n
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    exact Complex.exp_ofReal_mul_I θ
  change Complex.normSq (1 - Complex.exp ((θ : ℂ) * Complex.I)) = _
  rw [hexp]
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, add_zero]
  have hθ : θ = 2 * (θ / 2) := by ring
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [hθ, Real.cos_two_mul_eq_one_sub]
  have hsin := Real.sin_sq_add_cos_sq θ
  have hangle : θ / 2 = Real.pi * (x.val * y.val : ℕ) / n := by
    dsimp [θ]
    ring
  rw [hcos] at hsin ⊢
  rw [hangle] at hsin ⊢
  nlinarith

end PuncturedIntervalSumsets

namespace PuncturedIntervalSumsets

variable {n : ℕ} [NeZero n]

/-! **The sine formula for `v = -1`.**  Using `S_A(-ξ) = conj(S_A(ξ))`,
the squared modulus in the exact identity becomes
`4 |S_A(ξ)|² sin²(π ξ λ/(2k))`, yielding the representation count
`(1/k) ∑_{ξ≠0} |S_A(ξ)|² sin²(π ξ λ/(2k))`. -/

lemma representationCount_neg_one_sine
    (A : Finset (ZMod n)) (hn : n = 2 * A.card) (l : ZMod n) :
    (representationCount A (dilatedCompl A (-1)) l : ℝ) =
      (2 / (n : ℝ)) * ∑ ξ ∈ univ.erase 0,
        Complex.normSq (fourierSum A ξ) *
          Real.sin (Real.pi * (ξ.val * l.val : ℕ) / n) ^ 2 := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (NeZero.pos n)
  have hnR : (2 * (n : ℝ)) ≠ 0 := by positivity
  rw [representation_dilatedCompl_eq_normSq_sum A (-1) hn l]
  calc
    (∑ ξ ∈ univ.erase 0, Complex.normSq
        (fourierSum A ξ - (starRingEnd ℂ)
          (fourierSum A (((-1 : (ZMod n)ˣ) : ZMod n) * ξ)) *
            ZMod.stdAddChar (l * ξ))) / (2 * (n : ℝ)) =
        (∑ ξ ∈ univ.erase 0, 4 * (Complex.normSq (fourierSum A ξ) *
          Real.sin (Real.pi * (ξ.val * l.val : ℕ) / n) ^ 2)) /
            (2 * (n : ℝ)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro ξ hξ
      rw [normSq_sub_neg_one, mul_comm l ξ,
        normSq_one_sub_stdAddChar_mul]
      ring
    _ = (4 * ∑ ξ ∈ univ.erase 0, Complex.normSq (fourierSum A ξ) *
          Real.sin (Real.pi * (ξ.val * l.val : ℕ) / n) ^ 2) /
            (2 * (n : ℝ)) := by rw [Finset.mul_sum]
    _ = (2 / (n : ℝ)) * ∑ ξ ∈ univ.erase 0,
          Complex.normSq (fourierSum A ξ) *
            Real.sin (Real.pi * (ξ.val * l.val : ℕ) / n) ^ 2 := by
      field_simp [hnpos.ne', hnR]
      ring

lemma sub_eq_zero_iff_phase_im_eq_zero (z u : ℂ)
    (hu : u * (starRingEnd ℂ) u = 1) :
    z - (starRingEnd ℂ) z * u ^ 2 = 0 ↔ (z * (starRingEnd ℂ) u).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  constructor
  · intro h
    have hz : z = (starRingEnd ℂ) z * u ^ 2 := sub_eq_zero.mp h
    simp only [map_mul, conj_conj]
    symm
    calc
      z * (starRingEnd ℂ) u = ((starRingEnd ℂ) z * u ^ 2) * (starRingEnd ℂ) u := by rw [← hz]
      _ = (starRingEnd ℂ) z * (u * (u * (starRingEnd ℂ) u)) := by ring
      _ = (starRingEnd ℂ) z * u := by rw [hu]; ring
  · intro h
    have hh := congrArg (fun w : ℂ => w * u) h
    simp only [map_mul, conj_conj] at hh
    apply sub_eq_zero.mpr
    calc
      z = z * ((starRingEnd ℂ) u * u) := by
        rw [mul_comm ((starRingEnd ℂ) u) u, hu]
        ring
      _ = (z * (starRingEnd ℂ) u) * u := by ring
      _ = ((starRingEnd ℂ) z * u) * u := by rw [← hh]
      _ = (starRingEnd ℂ) z * u ^ 2 := by ring

variable {n : ℕ} [NeZero n]

/-- The half-angle phase occurring in the `v = 1` exact Fourier criterion. -/
noncomputable def fourierPhase (x y : ZMod n) : ℂ :=
  Complex.exp ((-(Real.pi * (x.val * y.val : ℕ) / n : ℝ) : ℂ) * Complex.I)

lemma conj_fourierPhase (x y : ZMod n) :
    (starRingEnd ℂ) (fourierPhase x y) =
      Complex.exp (((Real.pi * (x.val * y.val : ℕ) / n : ℝ) : ℂ) * Complex.I) := by
  rw [fourierPhase, ← Complex.exp_conj]
  congr 1
  simp

lemma fourierPhase_mul_conj (x y : ZMod n) :
    fourierPhase x y * (starRingEnd ℂ) (fourierPhase x y) = 1 := by
  rw [conj_fourierPhase, fourierPhase, ← Complex.exp_add]
  convert Complex.exp_zero using 1
  push_cast
  ring_nf

lemma conj_fourierPhase_sq (x y : ZMod n) :
    (starRingEnd ℂ) (fourierPhase x y) ^ 2 = ZMod.stdAddChar (x * y) := by
  rw [conj_fourierPhase, stdAddChar_mul_val, pow_two, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf

end PuncturedIntervalSumsets

namespace PuncturedIntervalSumsets

variable {n : ℕ} [NeZero n]

lemma normSq_sub_one_eq_zero_iff_phase
    (A : Finset (ZMod n)) (ξ l : ZMod n) :
    Complex.normSq (fourierSum A ξ - (starRingEnd ℂ) (fourierSum A ξ) *
      ZMod.stdAddChar (l * ξ)) = 0 ↔
        (fourierSum A ξ * fourierPhase ξ l).im = 0 := by
  rw [Complex.normSq_eq_zero]
  have hu : (starRingEnd ℂ) (fourierPhase ξ l) *
      (starRingEnd ℂ) ((starRingEnd ℂ) (fourierPhase ξ l)) = 1 := by
    rw [conj_conj, mul_comm]
    exact fourierPhase_mul_conj ξ l
  have h := sub_eq_zero_iff_phase_im_eq_zero
    (fourierSum A ξ) ((starRingEnd ℂ) (fourierPhase ξ l)) hu
  simpa only [conj_conj, conj_fourierPhase_sq, mul_comm l ξ] using h

lemma representationCount_one_eq_zero_iff
    (A : Finset (ZMod n)) (hn : n = 2 * A.card) (l : ZMod n) :
    representationCount A (dilatedCompl A 1) l = 0 ↔
      ∀ ξ ∈ univ.erase 0, (fourierSum A ξ * fourierPhase ξ l).im = 0 := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (NeZero.pos n)
  have hnR : (2 * (n : ℝ)) ≠ 0 := by positivity
  constructor
  · intro h
    have hreal : (representationCount A (dilatedCompl A 1) l : ℝ) = 0 := by
      exact_mod_cast h
    rw [representation_dilatedCompl_eq_normSq_sum A 1 hn l] at hreal
    have hsum : (∑ ξ ∈ univ.erase 0, Complex.normSq
        (fourierSum A ξ - (starRingEnd ℂ)
          (fourierSum A (((1 : (ZMod n)ˣ) : ZMod n) * ξ)) *
            ZMod.stdAddChar (l * ξ))) = 0 := by
      have hh := (div_eq_iff hnR).mp hreal
      simpa using hh
    have hnonneg : ∀ ξ ∈ univ.erase 0, 0 ≤ Complex.normSq
        (fourierSum A ξ - (starRingEnd ℂ)
          (fourierSum A (((1 : (ZMod n)ˣ) : ZMod n) * ξ)) *
            ZMod.stdAddChar (l * ξ)) := by
      intro ξ hξ
      exact Complex.normSq_nonneg _
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
    intro ξ hξ
    have hterm := hterms ξ hξ
    simp only [Units.val_one, one_mul] at hterm
    exact (normSq_sub_one_eq_zero_iff_phase A ξ l).mp hterm
  · intro h
    have hreal : (representationCount A (dilatedCompl A 1) l : ℝ) = 0 := by
      rw [representation_dilatedCompl_eq_normSq_sum A 1 hn l]
      apply (div_eq_iff hnR).mpr
      simp only [zero_mul]
      apply Finset.sum_eq_zero
      intro ξ hξ
      simp only [Units.val_one, one_mul]
      exact (normSq_sub_one_eq_zero_iff_phase A ξ l).mpr (h ξ hξ)
    exact_mod_cast hreal

lemma dilatedCompl_one (A : Finset (ZMod n)) :
    dilatedCompl A 1 = Aᶜ := by
  classical
  simp [dilatedCompl]

end PuncturedIntervalSumsets

namespace PuncturedIntervalSumsets

variable {n : ℕ} [NeZero n]

lemma not_mem_sumset_dilatedCompl_neg_one_iff
    (A : Finset (ZMod n)) (hn : n = 2 * A.card) (l : ZMod n) :
    l ∉ sumset A (dilatedCompl A (-1)) ↔
      ∀ ξ ∈ univ.erase 0, fourierSum A ξ ≠ 0 → n ∣ ξ.val * l.val := by
  constructor
  · intro h
    have hrep : representationCount A (dilatedCompl A (-1)) l = 0 := by
      by_contra hne
      have hpos : 0 < representationCount A (dilatedCompl A (-1)) l :=
        Nat.pos_of_ne_zero hne
      exact h (mem_sumset_iff_representationCount_pos.mpr hpos)
    exact (representationCount_neg_one_eq_zero_iff A hn l).mp hrep
  · intro h hmem
    have hpos := mem_sumset_iff_representationCount_pos.mp hmem
    have hzero := (representationCount_neg_one_eq_zero_iff A hn l).mpr h
    omega

/-! **The `v = +1` phase criterion.**  A residue `λ` is missing from
`A + comp A` exactly when `S_A(ξ) e^{-π i ξ λ/(2k)}` is real for every
nonzero frequency `ξ`; this is the pointwise vanishing condition in the
exact sum-of-squares identity for `v = 1`. -/

lemma zero_not_mem_sumset_dilatedCompl_neg_one (A : Finset (ZMod n)) :
    (0 : ZMod n) ∉ sumset A (dilatedCompl A (-1)) := by
  classical
  intro h
  rw [mem_sumset] at h
  obtain ⟨a, ha, b, hb, hab⟩ := h
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  simp only [Units.val_neg, Units.val_one, neg_one_mul] at hab
  have hay : a = y := by
    apply eq_of_sub_eq_zero
    simpa [sub_eq_add_neg] using hab
  subst y
  exact (Finset.mem_compl.mp hy) ha

/-! `fourierFrequencyData` packages the contribution of each frequency to
the gcd: `n` at `ξ = 0`, `0` when `S_A(ξ) = 0`, and `ξ.val` otherwise.
`fourierGcd A` is the gcd of these values, i.e. the gcd of `n` with the
nonzero Fourier support. -/

/-- Frequency data whose finite gcd is the gcd of `n` and all nonzero
support frequencies. Zero coefficients contribute zero and hence do not
change the gcd. -/
noncomputable def fourierFrequencyData (A : Finset (ZMod n)) (ξ : ZMod n) : ℕ := by
  classical
  exact if ξ = 0 then n else if fourierSum A ξ = 0 then 0 else ξ.val

/-- The gcd of the group order and the nonzero Fourier support. -/
noncomputable def fourierGcd (A : Finset (ZMod n)) : ℕ := by
  classical
  exact univ.gcd (fourierFrequencyData A)

@[simp] lemma fourierFrequencyData_zero (A : Finset (ZMod n)) :
    fourierFrequencyData A 0 = n := by
  classical
  simp [fourierFrequencyData]

lemma fourierFrequencyData_of_support {A : Finset (ZMod n)} {ξ : ZMod n}
    (hξ : ξ ≠ 0) (hF : fourierSum A ξ ≠ 0) :
    fourierFrequencyData A ξ = ξ.val := by
  classical
  simp [fourierFrequencyData, hξ, hF]

lemma fourierGcd_eq_one_iff_support (A : Finset (ZMod n)) :
    fourierGcd A = 1 ↔ ∀ ℓ : ℕ, ℓ < n →
      (∀ ξ ∈ univ.erase 0, fourierSum A ξ ≠ 0 → n ∣ ξ.val * ℓ) → ℓ = 0 := by
  classical
  have hnpos : 0 < n := NeZero.pos n
  have hn : ∃ a ∈ (univ : Finset (ZMod n)), fourierFrequencyData A a = n :=
    ⟨0, mem_univ _, fourierFrequencyData_zero A⟩
  have hgeneric := finset_gcd_eq_one_iff_dvd_mul_of_lt
    (univ : Finset (ZMod n)) (fourierFrequencyData A) hnpos hn
  change univ.gcd (fourierFrequencyData A) = 1 ↔ _
  constructor
  · intro hg ℓ hℓn hdiv
    apply (hgeneric.mp hg) ℓ hℓn
    intro ξ hξ
    by_cases hξ0 : ξ = 0
    · subst ξ
      simp
    · by_cases hF : fourierSum A ξ = 0
      · simp [fourierFrequencyData, hξ0, hF]
      · rw [fourierFrequencyData_of_support hξ0 hF]
        exact hdiv ξ (mem_erase.mpr ⟨hξ0, mem_univ _⟩) hF
  · intro H
    apply hgeneric.mpr
    intro ℓ hℓn hdiv
    apply H ℓ hℓn
    intro ξ hξ hF
    have hξ0 := (mem_erase.mp hξ).1
    have hh := hdiv ξ (mem_univ ξ)
    rwa [fourierFrequencyData_of_support hξ0 hF] at hh

end PuncturedIntervalSumsets

namespace PuncturedIntervalSumsets

variable {n : ℕ} [NeZero n]

/-! **The support-gcd characterisation for `v = -1`.**
`A - comp A = univ.erase 0` iff every nonzero residue has a representation,
iff no nonzero `ℓ` is annihilated by all support frequencies modulo `n`,
iff `fourierGcd A = 1`. -/

/-- The exact `v = -1` support-gcd characterization of `A - Aᶜ`. -/
lemma sumset_dilatedCompl_neg_one_eq_erase_zero_iff
    (A : Finset (ZMod n)) (hn : n = 2 * A.card) :
    sumset A (dilatedCompl A (-1)) = univ.erase 0 ↔ fourierGcd A = 1 := by
  classical
  constructor
  · intro hsum
    rw [fourierGcd_eq_one_iff_support]
    intro ℓ hℓn hdiv
    let l : ZMod n := ℓ
    have hlval : l.val = ℓ := by
      dsimp [l]
      exact ZMod.val_natCast_of_lt hℓn
    by_contra hℓ0
    have hl0 : l ≠ 0 := by
      intro hl
      apply hℓ0
      have hv := congrArg ZMod.val hl
      rw [hlval] at hv
      simpa using hv
    have hmem : l ∈ sumset A (dilatedCompl A (-1)) := by
      rw [hsum]
      exact mem_erase.mpr ⟨hl0, mem_univ _⟩
    have hnot : l ∉ sumset A (dilatedCompl A (-1)) :=
      (not_mem_sumset_dilatedCompl_neg_one_iff A hn l).mpr (by
        intro ξ hξ hF
        rw [hlval]
        exact hdiv ξ hξ hF)
    exact hnot hmem
  · intro hg
    have hg' := (fourierGcd_eq_one_iff_support A).mp hg
    ext l
    simp only [mem_erase, mem_univ, and_true]
    by_cases hl : l = 0
    · subst l
      simp [zero_not_mem_sumset_dilatedCompl_neg_one A]
    · have hmem : l ∈ sumset A (dilatedCompl A (-1)) := by
        by_contra hnot
        have hdiv := (not_mem_sumset_dilatedCompl_neg_one_iff A hn l).mp hnot
        have hval0 := hg' l.val (ZMod.val_lt l) hdiv
        exact hl ((ZMod.val_eq_zero l).mp hval0)
      simp [hl, hmem]

lemma fourierGcd_eq_one_of_fourierSum_one_ne_zero
    (A : Finset (ZMod n)) (hn1 : 1 < n) (hF : fourierSum A 1 ≠ 0) :
    fourierGcd A = 1 := by
  classical
  haveI : Fact (1 < n) := ⟨hn1⟩
  have h10 : (1 : ZMod n) ≠ 0 := one_ne_zero
  have h : fourierGcd A ∣ fourierFrequencyData A (1 : ZMod n) := by
    exact Finset.gcd_dvd (mem_univ _)
  rw [fourierFrequencyData_of_support h10 hF, ZMod.val_one] at h
  exact Nat.dvd_one.mp h

lemma sumset_dilatedCompl_neg_one_eq_erase_zero_of_fourierSum_one_ne_zero
    (A : Finset (ZMod n)) (hn : n = 2 * A.card) (hn1 : 1 < n)
    (hF : fourierSum A 1 ≠ 0) :
    sumset A (dilatedCompl A (-1)) = univ.erase 0 :=
  (sumset_dilatedCompl_neg_one_eq_erase_zero_iff A hn).mpr
    (fourierGcd_eq_one_of_fourierSum_one_ne_zero A hn1 hF)

lemma sumset_dilatedCompl_neg_one_eq_erase_zero_of_fourierSum_one_ne_zero_two_mul
    {k : ℕ} [NeZero (2 * k)] (A : Finset (ZMod (2 * k))) (hA : A.card = k)
    (hF : fourierSum A 1 ≠ 0) :
    sumset A (dilatedCompl A (-1)) = univ.erase 0 := by
  apply sumset_dilatedCompl_neg_one_eq_erase_zero_of_fourierSum_one_ne_zero A
  · rw [hA]
  · have := NeZero.pos (2 * k)
    omega
  · exact hF

/-- The article's `n = 2k` sine formula, with squared Fourier moduli. -/
lemma representationCount_neg_one_sine_two_mul {k : ℕ} [NeZero (2 * k)]
    (A : Finset (ZMod (2 * k))) (hA : A.card = k) (l : ZMod (2 * k)) :
    (representationCount A (dilatedCompl A (-1)) l : ℝ) =
      (1 / (k : ℝ)) * ∑ ξ ∈ univ.erase 0,
        ‖fourierSum A ξ‖ ^ 2 *
          Real.sin (Real.pi * (ξ.val * l.val : ℕ) / (2 * k)) ^ 2 := by
  classical
  have hn : 2 * k = 2 * A.card := by rw [hA]
  have hk : 0 < k := by
    have := NeZero.pos (2 * k)
    omega
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
  have h := representationCount_neg_one_sine A hn l
  simp only [Nat.cast_mul, Nat.cast_ofNat, Complex.normSq_eq_norm_sq] at h ⊢
  have hfactor : 2 / (2 * (k : ℝ)) = 1 / (k : ℝ) := by
    field_simp [hkR]
  rw [h, hfactor]

end PuncturedIntervalSumsets

namespace PuncturedIntervalSumsets

variable {n : ℕ} [NeZero n]

/-- The exact `v = +1` real-phase criterion for ordered representations by
`A + Aᶜ`. -/
lemma representationCount_compl_eq_zero_iff_phase
    (A : Finset (ZMod n)) (hn : n = 2 * A.card) (l : ZMod n) :
    representationCount A Aᶜ l = 0 ↔
      ∀ ξ ∈ univ.erase 0, (fourierSum A ξ * fourierPhase ξ l).im = 0 := by
  simpa only [dilatedCompl_one] using representationCount_one_eq_zero_iff A hn l

end PuncturedIntervalSumsets

namespace PuncturedIntervalSumsets

variable {n : ℕ} [NeZero n]

/-! **The real-phase form of the `v = +1` criterion.**  With
`fourierPhase ξ λ = exp(-π i ξ.val λ.val / n)` and `n = 2k`, the phase
condition is exactly that `S_A(ξ) * fourierPhase ξ λ` is real for every
nonzero `ξ`. -/

/-- Existential-real form of the exact `v = +1` phase criterion. -/
lemma representationCount_compl_eq_zero_iff_phase_real
    (A : Finset (ZMod n)) (hn : n = 2 * A.card) (l : ZMod n) :
    representationCount A Aᶜ l = 0 ↔
      ∀ ξ ∈ univ.erase 0, ∃ r : ℝ, fourierSum A ξ * fourierPhase ξ l = r := by
  rw [representationCount_compl_eq_zero_iff_phase A hn l]
  constructor
  · intro h ξ hξ
    have hi := h ξ hξ
    have hc : (starRingEnd ℂ) (fourierSum A ξ * fourierPhase ξ l) =
        fourierSum A ξ * fourierPhase ξ l := Complex.conj_eq_iff_im.mpr hi
    exact Complex.conj_eq_iff_real.mp hc
  · intro h ξ hξ
    obtain ⟨r, hr⟩ := h ξ hξ
    have hc : (starRingEnd ℂ) (fourierSum A ξ * fourierPhase ξ l) =
        fourierSum A ξ * fourierPhase ξ l :=
      Complex.conj_eq_iff_real.mpr ⟨r, hr⟩
    exact Complex.conj_eq_iff_im.mp hc

end PuncturedIntervalSumsets


/-!
# Chapter 6. The single-coefficient Fourier criterion

*Source: first block of `PuncturedIntervalRepairs.lean`.*

This chapter proves the single-coefficient criterion of the article: if a
unit frequency `ξ₀` satisfies `|S_A(ξ₀)| > k/2` and the power
`S_A(ξ₀)^{2k}` is not real, then `A` has the sumset property.  Dilation
reduces to `ξ₀ = 1`; Parseval separates the first frequency from every
other unit frequency, and the exceptional multipliers `v = -1` and
`v = +1` are handled by the stabilizer dictionary.  The Fourier symmetry
helper lemmas used here are proved in Chapter 2.
-/
/-! ## A direct proof of the single-coefficient criterion -/

namespace PuncturedIntervalSumsets

open Finset
open scoped BigOperators

/-! **The single-coefficient criterion.**  Dilation reduces to `ξ₀ = 1`.
Parseval on the four distinct frequencies `±1, ±v` forces
`|S_A(v)| < k/2 < |S_A(1)|`, so the `v ≠ ±1` branch applies.  For
`v = -1`, a translation stabilizer would force `ζ^u = 1`; for `v = +1`,
a reflection stabilizer would force `S_A(1)^{2k} ∈ ℝ`, contradicting the
phase hypothesis. -/

/-- The original single-coefficient criterion, with its proof completed. -/
theorem single_coefficient_criterion
    (k : ℕ) [NeZero (2 * k)]
    (A : Finset (ZMod (2 * k))) (hA : A.card = k)
    (ξ₀ : (ZMod (2 * k))ˣ)
    (hmod : (k : ℝ) / 2 < ‖fourierSum A (ξ₀ : ZMod (2 * k))‖)
    (hphase : ((fourierSum A (ξ₀ : ZMod (2 * k))) ^ (2 * k)).im ≠ 0) :
    IsSumsetProperty A := by
  classical
  have hk : 0 < k := by have := NeZero.pos (2 * k); omega
  haveI : Fact (1 < 2 * k) := ⟨by omega⟩
  let ξ : ZMod (2 * k) := ξ₀
  have hξ0 : ξ ≠ 0 := Units.ne_zero ξ₀
  have hF0 : fourierSum A ξ ≠ 0 := by
    intro h
    change (k : ℝ) / 2 < ‖fourierSum A ξ‖ at hmod
    rw [h, norm_zero] at hmod
    have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have hξneg : ξ ≠ -ξ := by
    intro h
    have he : (starRingEnd ℂ) (fourierSum A ξ) = fourierSum A ξ := by
      rw [← repair_fourierSum_neg, ← h]
    apply hphase
    apply repair_im_zero_of_conj_eq
    rw [map_pow, he]
  apply isSumsetProperty_of_affine_rigid
  intro v u hfix
  have hF := repair_fourierSum_affine A v u ξ
  rw [hfix] at hF
  have hnorm : ‖fourierSum A ((v : ZMod (2 * k)) * ξ)‖ =
      ‖fourierSum A ξ‖ := by
    have h := congrArg norm hF
    simpa only [norm_mul, norm_stdAddChar, one_mul] using h.symm
  have hv : v = 1 ∨ v = -1 := by
    by_contra h
    push Not at h
    obtain ⟨hv1, hvm1⟩ := h
    let η : ZMod (2 * k) := (v : ZMod (2 * k)) * ξ
    have hη0 : η ≠ 0 := unitMul_ne_zero hξ0
    have hηξ : η ≠ ξ := by
      intro hh
      apply hv1
      apply Units.ext
      apply ξ₀.isUnit.mul_left_injective
      simpa [η, ξ] using hh
    have hηnξ : η ≠ -ξ := by
      intro hh
      apply hvm1
      apply Units.ext
      apply ξ₀.isUnit.mul_left_injective
      simpa only [Units.val_neg, Units.val_one, neg_one_mul] using hh
    have hηneg : η ≠ -η := by
      intro hh
      apply hξneg
      apply v.isUnit.mul_right_injective
      simpa only [mul_neg] using hh
    have hd : Disjoint ({ξ, -ξ} : Finset (ZMod (2 * k))) {η, -η} := by
      simp only [Finset.disjoint_left, mem_insert, mem_singleton]
      intro x hx hy
      rcases hx with rfl | rfl <;> rcases hy with he | he
      · exact hηξ he.symm
      · exact hηnξ (by simpa using congrArg Neg.neg he.symm)
      · exact hηnξ he.symm
      · exact hηξ (by simpa using congrArg Neg.neg he.symm)
    have hsub : ({ξ, -ξ} ∪ {η, -η} : Finset (ZMod (2 * k))) ⊆ univ.erase 0 := by
      intro x hx
      simp only [mem_union, mem_insert, mem_singleton] at hx
      simp only [mem_erase, mem_univ, and_true]
      rcases hx with (rfl | rfl) | (rfl | rfl)
      · exact hξ0
      · exact neg_ne_zero.mpr hξ0
      · exact hη0
      · exact neg_ne_zero.mpr hη0
    have hb := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => Complex.normSq_nonneg (fourierSum A x))
    rw [Finset.sum_union hd, Finset.sum_pair hξneg, Finset.sum_pair hηneg,
      parseval_nonzero_half A (by omega)] at hb
    simp only [Complex.normSq_eq_norm_sq, repair_norm_fourierSum_neg] at hb
    change ‖fourierSum A ξ‖ ^ 2 + ‖fourierSum A ξ‖ ^ 2 +
      (‖fourierSum A ((v : ZMod (2 * k)) * ξ)‖ ^ 2 +
        ‖fourierSum A ((v : ZMod (2 * k)) * ξ)‖ ^ 2) ≤ (A.card : ℝ) ^ 2 at hb
    rw [hnorm, hA] at hb
    have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    change (k : ℝ) / 2 < ‖fourierSum A ξ‖ at hmod
    nlinarith [norm_nonneg (fourierSum A ξ)]
  rcases hv with rfl | rfl
  · refine ⟨rfl, ?_⟩
    simp only [Units.val_one, one_mul] at hF
    have hc : ZMod.stdAddChar (u * ξ) = 1 := by
      apply mul_right_cancel₀ hF0
      simpa only [one_mul] using hF.symm
    have huξ : u * ξ = 0 := ZMod.injective_stdAddChar (by simpa using hc)
    apply ξ₀.isUnit.mul_left_injective
    simpa only [zero_mul] using huξ
  · exfalso
    simp only [Units.val_neg, Units.val_one, neg_one_mul, repair_fourierSum_neg] at hF
    have hp := congrArg (fun z : ℂ => z ^ (2 * k)) hF
    change fourierSum A ξ ^ (2 * k) =
      (ZMod.stdAddChar (u * ξ) * (starRingEnd ℂ) (fourierSum A ξ)) ^ (2 * k) at hp
    rw [mul_pow, repair_stdAddChar_pow, one_mul, ← map_pow] at hp
    exact hphase (repair_im_zero_of_conj_eq _ hp.symm)

end PuncturedIntervalSumsets


/-!
# Chapter 7. Additive energy and its exact Fourier gap

*Source module: `PuncturedIntervalEnergy.lean`.*

The additive energy `E(A,B) = ∑_λ r_{A+B}(λ)²` counts collisions among
sums.  Fourier inversion gives the standard fourth-moment formula, and for
a half-density set `A` and a unit `v` the difference
`E(A,A) - E(A, v·comp A)` becomes an exact sum of squares of modulus
differences.  Thus a positive energy gap forces a positive Fourier modulus
defect, hence a positive representation count for every residue.  The chapter
also records the quantitative inequalities
`E(A,A) - E(A,v·comp A) ≤ k Δ_v(A)` and
`r_{A+v·comp A}(λ) ≥ (E(A,A)-E(A,v·comp A))/(4k²)`.
-/


set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

open Finset Complex
open scoped BigOperators

namespace PuncturedIntervalSumsets

variable {n : ℕ} [NeZero n]

/-- The Fourier transform of an ordered representation function. -/
lemma fourier_representation (A B : Finset (ZMod n)) (ξ : ZMod n) :
    fourier (fun l => representation A B l) ξ =
      fourierSum A ξ * fourierSum B ξ := by
  classical
  calc
    fourier (fun l => representation A B l) ξ =
        ∑ l : ZMod n, ∑ a ∈ A, ∑ b ∈ B,
          if a + b = l then ZMod.stdAddChar (l * ξ) else 0 := by
      simp only [fourier, representation, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    _ = ∑ a ∈ A, ∑ l : ZMod n, ∑ b ∈ B,
          if a + b = l then ZMod.stdAddChar (l * ξ) else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ l : ZMod n,
          if a + b = l then ZMod.stdAddChar (l * ξ) else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ a ∈ A, ∑ b ∈ B, ZMod.stdAddChar ((a + b) * ξ) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      simp
    _ = fourierSum A ξ * fourierSum B ξ := by
      rw [fourierSum, fourierSum, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [show (a + b) * ξ = a * ξ + b * ξ by ring, AddChar.map_add_eq_mul]

/-- Additive energy of two finite sets, as a real number. -/
noncomputable def additiveEnergy (A B : Finset (ZMod n)) : ℝ :=
  ∑ l : ZMod n, (representationCount A B l : ℝ) ^ 2

/-- Fourier/Parseval formula for additive energy. -/
lemma additiveEnergy_eq_fourier (A B : Finset (ZMod n)) :
    additiveEnergy A B = (n : ℝ)⁻¹ *
      ∑ ξ : ZMod n, Complex.normSq (fourierSum A ξ) * Complex.normSq (fourierSum B ξ) := by
  classical
  have h := parseval_normSq (fun l => representation A B l)
  simp only [fourier_representation, Complex.normSq_mul] at h
  have h' : (∑ ξ : ZMod n,
      Complex.normSq (fourierSum A ξ) * Complex.normSq (fourierSum B ξ)) =
      (n : ℝ) * additiveEnergy A B := by
    simpa [additiveEnergy, representation_eq_cast_count, Complex.normSq_natCast, pow_two] using h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  rw [h']
  field_simp

/-- Separate the zero frequency in the energy formula. -/
lemma additiveEnergy_eq_zero_add_nonzero (A B : Finset (ZMod n)) :
    additiveEnergy A B = (n : ℝ)⁻¹ *
      ((A.card * B.card : ℕ) : ℝ) ^ 2 +
      (n : ℝ)⁻¹ * ∑ ξ ∈ univ.erase 0,
        Complex.normSq (fourierSum A ξ) * Complex.normSq (fourierSum B ξ) := by
  classical
  rw [additiveEnergy_eq_fourier]
  have h := Finset.sum_erase_add (univ : Finset (ZMod n))
    (fun ξ => Complex.normSq (fourierSum A ξ) * Complex.normSq (fourierSum B ξ))
    (Finset.mem_univ 0)
  simp only [fourierSum_zero, Complex.normSq_natCast] at h
  rw [← h]
  push_cast
  ring

/-! **The exact Fourier gap for additive energy.**  Subtracting the two
fourth-moment formulas and symmetrising the summand gives
`(1/4k) ∑_{ξ≠0} (|S_A(ξ)|² - |S_A(vξ)|²)²`.  The identity holds for every
unit `v`, including `v = ±1` where the gap vanishes. -/

/-- The exact additive-energy gap for a half-density set and a unit-dilated
complement. -/
lemma additiveEnergy_sub_dilatedCompl (A : Finset (ZMod n)) (v : (ZMod n)ˣ)
    (hn : n = 2 * A.card) :
    additiveEnergy A A - additiveEnergy A (dilatedCompl A v) =
      (∑ ξ ∈ univ.erase 0,
        (Complex.normSq (fourierSum A ξ) -
          Complex.normSq (fourierSum A ((v : ZMod n) * ξ))) ^ 2) / (2 * (n : ℝ)) := by
  classical
  let x : ZMod n → ℝ := fun ξ => Complex.normSq (fourierSum A ξ)
  let y : ZMod n → ℝ := fun ξ => Complex.normSq (fourierSum A ((v : ZMod n) * ξ))
  let Z : ℝ := ((A.card * A.card : ℕ) : ℝ) ^ 2
  let Sxx : ℝ := ∑ ξ ∈ univ.erase 0, x ξ * x ξ
  let Sxy : ℝ := ∑ ξ ∈ univ.erase 0, x ξ * y ξ
  let Ssq : ℝ := ∑ ξ ∈ univ.erase 0, (x ξ - y ξ) ^ 2
  have hBterm : (∑ ξ ∈ univ.erase 0,
      Complex.normSq (fourierSum A ξ) *
        Complex.normSq (fourierSum (dilatedCompl A v) ξ)) =
      ∑ ξ ∈ univ.erase 0, x ξ * y ξ := by
    apply Finset.sum_congr rfl
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
    rw [fourierSum_dilatedCompl A v hξ0]
    simp [x, y]
  have hE1 : additiveEnergy A A = (n : ℝ)⁻¹ * Z + (n : ℝ)⁻¹ * Sxx := by
    simpa [x, Z, Sxx] using additiveEnergy_eq_zero_add_nonzero A A
  have hE2 : additiveEnergy A (dilatedCompl A v) =
      (n : ℝ)⁻¹ * Z + (n : ℝ)⁻¹ * Sxy := by
    have h := additiveEnergy_eq_zero_add_nonzero A (dilatedCompl A v)
    rw [card_dilatedCompl_half A v hn, hBterm] at h
    simpa [x, y, Z, Sxy] using h
  have hyy_xx : (∑ ξ ∈ univ.erase 0, y ξ * y ξ) = Sxx := by
    simpa [x, y, Sxx] using
      (sum_nonzero_unitMul v (fun ξ =>
        Complex.normSq (fourierSum A ξ) * Complex.normSq (fourierSum A ξ)))
  have hsquare : Ssq = 2 * Sxx - 2 * Sxy := by
    calc
      Ssq = ∑ ξ ∈ univ.erase 0, (x ξ * x ξ + y ξ * y ξ - 2 * (x ξ * y ξ)) := by
        dsimp [Ssq]
        apply Finset.sum_congr rfl
        intro ξ hξ
        ring
      _ = (∑ ξ ∈ univ.erase 0, x ξ * x ξ) +
          (∑ ξ ∈ univ.erase 0, y ξ * y ξ) -
          2 * (∑ ξ ∈ univ.erase 0, x ξ * y ξ) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [← Finset.mul_sum]
      _ = 2 * Sxx - 2 * Sxy := by
        rw [hyy_xx]
        dsimp [Sxy]
        ring
  change additiveEnergy A A - additiveEnergy A (dilatedCompl A v) =
    Ssq / (2 * (n : ℝ))
  rw [hE1, hE2, hsquare]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  field_simp [hn'] ; ring

lemma modulusDefect_nonneg (A : Finset (ZMod n)) (v : (ZMod n)ˣ) :
    0 ≤ modulusDefect A v := by
  unfold modulusDefect
  apply Finset.sum_nonneg
  intro ξ hξ
  exact sq_nonneg _

lemma modulusDefect_pos_of_additiveEnergy_gap_pos (A : Finset (ZMod n)) (v : (ZMod n)ˣ)
    (hn : n = 2 * A.card)
    (hgap : 0 < additiveEnergy A A - additiveEnergy A (dilatedCompl A v)) :
    0 < modulusDefect A v := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (NeZero.pos n)
  rw [additiveEnergy_sub_dilatedCompl A v hn] at hgap
  have hSsq : 0 < ∑ ξ ∈ univ.erase 0,
      (Complex.normSq (fourierSum A ξ) -
        Complex.normSq (fourierSum A ((v : ZMod n) * ξ))) ^ 2 :=
    (div_pos_iff_of_pos_right (by positivity : 0 < 2 * (n : ℝ))).mp hgap
  by_contra hdef
  have hdef0 : modulusDefect A v = 0 :=
    le_antisymm (le_of_not_gt hdef) (modulusDefect_nonneg A v)
  unfold modulusDefect at hdef0
  have hnonneg : ∀ ξ ∈ univ.erase 0, 0 ≤
      (‖fourierSum A ξ‖ - ‖fourierSum A ((v : ZMod n) * ξ)‖) ^ 2 := by
    intro ξ hξ
    exact sq_nonneg _
  have hterms : ∀ ξ ∈ univ.erase 0,
      (‖fourierSum A ξ‖ - ‖fourierSum A ((v : ZMod n) * ξ)‖) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdef0
  have hzero : (∑ ξ ∈ univ.erase 0,
      (Complex.normSq (fourierSum A ξ) -
        Complex.normSq (fourierSum A ((v : ZMod n) * ξ))) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro ξ hξ
    have hd : ‖fourierSum A ξ‖ - ‖fourierSum A ((v : ZMod n) * ξ)‖ = 0 :=
      sq_eq_zero_iff.mp (hterms ξ hξ)
    have hnorm : ‖fourierSum A ξ‖ = ‖fourierSum A ((v : ZMod n) * ξ)‖ :=
      sub_eq_zero.mp hd
    simp [Complex.normSq_eq_norm_sq, hnorm]
  linarith

/-- A strict additive-energy gap is a full-sumset criterion. -/
lemma sumset_dilatedCompl_eq_univ_of_additiveEnergy_gap_pos
    (A : Finset (ZMod n)) (v : (ZMod n)ˣ) (hn : n = 2 * A.card)
    (hgap : 0 < additiveEnergy A A - additiveEnergy A (dilatedCompl A v)) :
    sumset A (dilatedCompl A v) = univ :=
  sumset_dilatedCompl_eq_univ_of_modulusDefect_pos A v hn
    (modulusDefect_pos_of_additiveEnergy_gap_pos A v hn hgap)

lemma norm_fourierSum_le_card (A : Finset (ZMod n)) (ξ : ZMod n) :
    ‖fourierSum A ξ‖ ≤ (A.card : ℝ) := by
  classical
  calc
    ‖fourierSum A ξ‖ ≤ ∑ a ∈ A, ‖ZMod.stdAddChar (a * ξ)‖ :=
      norm_sum_le _ _
    _ = (A.card : ℝ) := by simp

/-! **Energy gap controls the modulus defect.**  Since every Fourier
coefficient has modulus at most `|A| = k`, the difference of squares is at
most `2k` times the difference of moduli.  Squaring gives
`E(A,A) - E(A, v·comp A) ≤ k Δ_v(A)`. -/

lemma additiveEnergy_sub_le_card_mul_modulusDefect
    (A : Finset (ZMod n)) (v : (ZMod n)ˣ) (hn : n = 2 * A.card) :
    additiveEnergy A A - additiveEnergy A (dilatedCompl A v) ≤
      (A.card : ℝ) * modulusDefect A v := by
  classical
  have hpoint : ∀ ξ ∈ univ.erase 0,
      (Complex.normSq (fourierSum A ξ) -
        Complex.normSq (fourierSum A ((v : ZMod n) * ξ))) ^ 2 ≤
      4 * (A.card : ℝ) ^ 2 *
        (‖fourierSum A ξ‖ - ‖fourierSum A ((v : ZMod n) * ξ)‖) ^ 2 := by
    intro ξ hξ
    have ha := norm_fourierSum_le_card A ξ
    have hb := norm_fourierSum_le_card A ((v : ZMod n) * ξ)
    simp only [Complex.normSq_eq_norm_sq]
    have hab : 0 ≤ ‖fourierSum A ξ‖ + ‖fourierSum A ((v : ZMod n) * ξ)‖ :=
      add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsum_le : ‖fourierSum A ξ‖ + ‖fourierSum A ((v : ZMod n) * ξ)‖ ≤
        2 * (A.card : ℝ) := by linarith
    have hfactor : (‖fourierSum A ξ‖ + ‖fourierSum A ((v : ZMod n) * ξ)‖) ^ 2 ≤
        (2 * (A.card : ℝ)) ^ 2 :=
      (sq_le_sq₀ hab (by positivity)).mpr hsum_le
    calc
      (‖fourierSum A ξ‖ ^ 2 - ‖fourierSum A ((v : ZMod n) * ξ)‖ ^ 2) ^ 2 =
          (‖fourierSum A ξ‖ - ‖fourierSum A ((v : ZMod n) * ξ)‖) ^ 2 *
            (‖fourierSum A ξ‖ + ‖fourierSum A ((v : ZMod n) * ξ)‖) ^ 2 := by ring
      _ ≤ (‖fourierSum A ξ‖ - ‖fourierSum A ((v : ZMod n) * ξ)‖) ^ 2 *
            (2 * (A.card : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hfactor (sq_nonneg _)
      _ = 4 * (A.card : ℝ) ^ 2 *
            (‖fourierSum A ξ‖ - ‖fourierSum A ((v : ZMod n) * ξ)‖) ^ 2 := by ring
  have hsum : (∑ ξ ∈ univ.erase 0,
      (Complex.normSq (fourierSum A ξ) -
        Complex.normSq (fourierSum A ((v : ZMod n) * ξ))) ^ 2) ≤
      ∑ ξ ∈ univ.erase 0, 4 * (A.card : ℝ) ^ 2 *
        (‖fourierSum A ξ‖ - ‖fourierSum A ((v : ZMod n) * ξ)‖) ^ 2 :=
    Finset.sum_le_sum hpoint
  have hsum' : (∑ ξ ∈ univ.erase 0,
      (Complex.normSq (fourierSum A ξ) -
        Complex.normSq (fourierSum A ((v : ZMod n) * ξ))) ^ 2) ≤
      4 * (A.card : ℝ) ^ 2 * modulusDefect A v := by
    apply hsum.trans_eq
    unfold modulusDefect
    rw [Finset.mul_sum]
  rw [additiveEnergy_sub_dilatedCompl A v hn]
  have hnreal : (n : ℝ) = 2 * (A.card : ℝ) := by exact_mod_cast hn
  have hm : 0 < A.card := by
    by_contra h
    have hnpos := NeZero.pos n
    omega
  have hmpos : (0 : ℝ) < A.card := by exact_mod_cast hm
  rw [hnreal]
  apply (div_le_iff₀ (by positivity : 0 < 2 * (2 * (A.card : ℝ)))).mpr
  calc
    (∑ ξ ∈ univ.erase 0,
        (Complex.normSq (fourierSum A ξ) -
          Complex.normSq (fourierSum A ((v : ZMod n) * ξ))) ^ 2) ≤
        4 * (A.card : ℝ) ^ 2 * modulusDefect A v := hsum'
    _ = (A.card : ℝ) * modulusDefect A v * (2 * (2 * (A.card : ℝ))) := by ring

/-! Combining the energy-defect inequality with the spectral lower bound
yields the representation estimate
`r_{A+v·comp A}(λ) ≥ (E(A,A)-E(A,v·comp A))/(4k²)`. -/

lemma energy_gap_div_le_representationCount (A : Finset (ZMod n)) (v : (ZMod n)ˣ)
    (hn : n = 2 * A.card) (l : ZMod n) :
    (additiveEnergy A A - additiveEnergy A (dilatedCompl A v)) /
        (4 * (A.card : ℝ) ^ 2) ≤
      (representationCount A (dilatedCompl A v) l : ℝ) := by
  have hm : 0 < A.card := by
    by_contra h
    have hnpos := NeZero.pos n
    omega
  have hmpos : (0 : ℝ) < A.card := by exact_mod_cast hm
  have hbound := additiveEnergy_sub_le_card_mul_modulusDefect A v hn
  have hlower := modulusDefect_div_le_representationCount A v hn l
  have hnreal : (n : ℝ) = 2 * (A.card : ℝ) := by exact_mod_cast hn
  rw [hnreal] at hlower
  calc
    (additiveEnergy A A - additiveEnergy A (dilatedCompl A v)) /
        (4 * (A.card : ℝ) ^ 2) ≤
        ((A.card : ℝ) * modulusDefect A v) / (4 * (A.card : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hbound (by positivity)
    _ = modulusDefect A v / (2 * (2 * (A.card : ℝ))) := by
      field_simp [ne_of_gt hmpos] ; ring
    _ ≤ (representationCount A (dilatedCompl A v) l : ℝ) := hlower

end PuncturedIntervalSumsets


/-!
# Part II. Hole perturbations (article Section 3)
-/

/-!
# Chapter 8. Boundary cuts, hole sets and swapped-set infrastructure

*Sources: `PuncturedIntervalBoundary.lean`, `PuncturedIntervalHoles.lean`,
and the auxiliary prefix of `PuncturedIntervalEndpoint.lean`.*

This foundational chapter collects the boundary-cut algebra and the
antipodal swapped-hole construction `A_H = (I \ H) ∪ (H + k)` used by the
hole-perturbation theorems that follow.  It also records the elementary
membership lemmas for `A_H` and the local reflection/swapped-set helpers
that later chapters need before the endpoint section itself.
-/

/-!
## Boundary-cut algebra

*Source module: `PuncturedIntervalBoundary.lean`.*

The boundary cut `∂_A(d) = |A \ (A+d)|` counts elements of `A` whose
translate by `-d` leaves `A`.  On a finite group it is half the size of the
symmetric difference `A Δ (A+d)`, is even in `d`, and is `1`-Lipschitz
with respect to symmetric difference of sets.  These identities bridge the
combinatorial run descriptions and affine invariance.
-/


set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

open Finset
open scoped symmDiff

namespace PuncturedIntervalSumsets

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The boundary cut is the part of `A` outside its translate by `d`. -/
lemma boundary_eq_card_sdiff_image (A : Finset G) (d : G) :
    boundary A d = (A \ A.image (fun a => a + d)).card := by
  classical
  unfold boundary
  congr 1
  ext a
  simp only [mem_filter, mem_sdiff, mem_image]
  constructor
  · rintro ⟨ha, hd⟩
    refine ⟨ha, ?_⟩
    rintro ⟨b, hb, hba⟩
    apply hd
    have : a - d = b := by rw [← hba]; abel
    rwa [this]
  · rintro ⟨ha, hd⟩
    refine ⟨ha, ?_⟩
    intro had
    apply hd
    exact ⟨a - d, had, by abel⟩

/-- The two one-sided boundary cuts of a set and its translate have equal size. -/
lemma card_filter_sub_mem_add_neg (A : Finset G) (d : G) :
    (A.filter fun a => a - d ∈ A).card =
      (A.filter fun a => a + d ∈ A).card := by
  classical
  have hf : Function.Injective (fun a : G => a - d) := by
    intro a b hab
    have h := congrArg (fun x : G => x + d) hab
    simpa using h
  have himage : (A.filter fun a => a - d ∈ A).image (fun a => a - d) =
      A.filter fun a => a + d ∈ A := by
    ext b
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, had⟩, rfl⟩
      exact ⟨had, by simpa using ha⟩
    · rintro ⟨hb, hbd⟩
      refine ⟨b + d, ⟨hbd, ?_⟩, ?_⟩
      · simpa using hb
      · abel
  rw [← himage, card_image_of_injective _ hf]

/-- Boundary cuts are even in the translation distance. -/
lemma boundary_neg (A : Finset G) (d : G) :
    boundary A (-d) = boundary A d := by
  classical
  have hcard := card_filter_sub_mem_add_neg A d
  have h₁ := Finset.card_filter_add_card_filter_not
    (s := A) (fun a => a - d ∈ A)
  have h₂ := Finset.card_filter_add_card_filter_not
    (s := A) (fun a => a - (-d) ∈ A)
  simp only [sub_neg_eq_add] at h₂
  unfold boundary
  simp only [sub_neg_eq_add]
  omega

@[simp] lemma boundary_zero (A : Finset G) : boundary A 0 = 0 := by
  classical
  simp [boundary]

/-- A translate has the same cardinality, expressed for the image used in `boundary`. -/
lemma card_image_add_right (A : Finset G) (d : G) :
    (A.image (fun a => a + d)).card = A.card := by
  classical
  apply card_image_of_injective
  intro a b hab
  exact add_right_cancel hab

/-- Twice a boundary cut is the cardinality of the corresponding symmetric difference. -/
lemma two_mul_boundary_eq_card_symmDiff (A : Finset G) (d : G) :
    2 * boundary A d = (A ∆ A.image (fun a => a + d)).card := by
  classical
  let B := A.image (fun a => a + d)
  have hcard : A.card = B.card := (card_image_add_right A d).symm
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  have hsplit : (A ∆ B).card = (A \ B).card + (B \ A).card := by
    rw [Finset.symmDiff_def, card_union_of_disjoint hdisj]
  have hcomm : (B \ A).card = (A \ B).card := card_sdiff_comm hcard.symm
  rw [boundary_eq_card_sdiff_image]
  change 2 * (A \ B).card = (A ∆ B).card
  omega

/-- Boundary cuts are Lipschitz with constant one for the symmetric-difference metric. -/
lemma boundary_le_boundary_add_card_symmDiff (A B : Finset G) (d : G) :
    boundary A d ≤ boundary B d + (A ∆ B).card := by
  classical
  let Ad := A.image (fun a => a + d)
  let Bd := B.image (fun a => a + d)
  have htri₁ : A ∆ Ad ⊆ (A ∆ B) ∪ (B ∆ Ad) := by
    simpa only [sup_eq_union] using
      (symmDiff_triangle (a := A) (b := B) (c := Ad))
  have htri₂ : B ∆ Ad ⊆ (B ∆ Bd) ∪ (Bd ∆ Ad) := by
    simpa only [sup_eq_union] using
      (symmDiff_triangle (a := B) (b := Bd) (c := Ad))
  have hsub : A ∆ Ad ⊆ (A ∆ B) ∪ (B ∆ Bd) ∪ (Bd ∆ Ad) := by
    intro x hx
    have hx' := htri₁ hx
    simp only [mem_union] at hx' ⊢
    rcases hx' with hx | hx
    · exact Or.inl (Or.inl hx)
    · have hx'' := htri₂ hx
      simp only [mem_union] at hx''
      rcases hx'' with hx'' | hx''
      · exact Or.inl (Or.inr hx'')
      · exact Or.inr hx''
  have hcard := card_le_card hsub
  have hcard_union₁ : ((A ∆ B) ∪ (B ∆ Bd) ∪ (Bd ∆ Ad)).card ≤
      (A ∆ B).card + (B ∆ Bd).card + (Bd ∆ Ad).card := by
    calc
      _ ≤ ((A ∆ B) ∪ (B ∆ Bd)).card + (Bd ∆ Ad).card := card_union_le _ _
      _ ≤ ((A ∆ B).card + (B ∆ Bd).card) + (Bd ∆ Ad).card :=
        Nat.add_le_add_right (card_union_le _ _) _
  have hinj : Function.Injective (fun a : G => a + d) := by
    intro a b hab
    exact add_right_cancel hab
  have himage : Bd ∆ Ad = (B ∆ A).image (fun a => a + d) := by
    symm
    simpa [Bd, Ad] using
      (Finset.image_symmDiff B A (f := fun a : G => a + d) hinj)
  have hcard_image : (Bd ∆ Ad).card = (A ∆ B).card := by
    calc
      (Bd ∆ Ad).card = ((B ∆ A).image (fun a => a + d)).card := congrArg card himage
      _ = (B ∆ A).card := card_image_of_injective _ hinj
      _ = (A ∆ B).card := by rw [symmDiff_comm (a := B) (b := A)]
  have hA := two_mul_boundary_eq_card_symmDiff A d
  have hB := two_mul_boundary_eq_card_symmDiff B d
  change 2 * boundary A d = (A ∆ Ad).card at hA
  change 2 * boundary B d = (B ∆ Bd).card at hB
  rw [hcard_image] at hcard_union₁
  omega

/-! The two-sided Lipschitz bound for boundary cuts under symmetric
difference: changing `A` to `B` changes `∂(-)` by at most `|A Δ B|`.  It is
applied to compare `A_H` with the half-interval. -/

/-- The two-sided sharp symmetric-difference perturbation bound. -/
lemma boundary_dist_le_card_symmDiff (A B : Finset G) (d : G) :
    (boundary A d ≤ boundary B d + (A ∆ B).card) ∧
      (boundary B d ≤ boundary A d + (A ∆ B).card) := by
  constructor
  · exact boundary_le_boundary_add_card_symmDiff A B d
  · rw [symmDiff_comm]
    exact boundary_le_boundary_add_card_symmDiff B A d

end PuncturedIntervalSumsets



/-!
## Hole sets and the antipodal swap

*Source module: `PuncturedIntervalHoles.lean`.*

The half-interval `I = {0,...,k-1}` is the reference set whose boundary cut
is the circular distance `‖d‖`.  A hole set `H ⊆ I` produces the antipodal
swapped-hole set

  A_H = (I \ H) ∪ (H + k) ⊆ Z/2kZ,

which satisfies `comp A_H = A_H + k`.  This chapter records basic cardinality
and membership facts, proves the perturbation estimate
`|∂_{A_H}(d) - ‖d‖| ≤ 2|H|`, and shows that a large circular distance of a
unit multiplier prevents it from occurring in a nontrivial affine stabilizer.
-/


set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

open Finset
open scoped symmDiff

namespace PuncturedIntervalSumsets

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The circular distance from zero, as a natural number. -/
def circularDist {n : ℕ} (x : ZMod n) : ℕ := x.valMinAbs.natAbs

/-- The residues `0, ..., k-1` in `ZMod (2*k)`. -/
def halfInterval (k : ℕ) : Finset (ZMod (2 * k)) :=
  (Finset.range k).image fun i : ℕ => (i : ZMod (2 * k))

/-- The image of a natural-number hole set in `ZMod (2*k)`. -/
def holeCast (k : ℕ) (H : Finset ℕ) : Finset (ZMod (2 * k)) :=
  H.image fun h : ℕ => (h : ZMod (2 * k))

/-- The antipodal translate of a natural-number hole set. -/
def holeShift (k : ℕ) (H : Finset ℕ) : Finset (ZMod (2 * k)) :=
  H.image fun h : ℕ => (h : ZMod (2 * k)) + (k : ZMod (2 * k))

/-- Swap each hole in the half-interval for its antipode. -/
def swappedHoles (k : ℕ) (H : Finset ℕ) : Finset (ZMod (2 * k)) :=
  (halfInterval k \ holeCast k H) ∪ holeShift k H

section ZModHoles

variable {k : ℕ} [NeZero (2 * k)]

lemma halfInterval_pos : 0 < k := by
  have h := NeZero.pos (2 * k)
  omega

lemma mem_halfInterval {x : ZMod (2 * k)} :
    x ∈ halfInterval k ↔ x.val < k := by
  constructor
  · intro hx
    rw [halfInterval, mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [mem_range] at hi
    rw [ZMod.val_natCast_of_lt (by omega : i < 2 * k)]
    exact hi
  · intro hx
    rw [halfInterval, mem_image]
    exact ⟨x.val, mem_range.mpr hx, ZMod.natCast_zmod_val x⟩

lemma card_halfInterval : (halfInterval k).card = k := by
  classical
  rw [halfInterval, card_image_of_injOn]
  · exact card_range k
  · intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have h := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt (by omega : a < 2 * k),
      ZMod.val_natCast_of_lt (by omega : b < 2 * k)] at h
    exact h

lemma holeCast_subset_halfInterval {H : Finset ℕ} (hH : H ⊆ range k) :
    holeCast k H ⊆ halfInterval k := by
  intro x hx
  rw [holeCast, mem_image] at hx
  rcases hx with ⟨h, hh, rfl⟩
  rw [mem_halfInterval, ZMod.val_natCast_of_lt (by
    have := mem_range.mp (hH hh)
    omega : h < 2 * k)]
  exact mem_range.mp (hH hh)

lemma card_holeCast {H : Finset ℕ} (hH : H ⊆ range k) :
    (holeCast k H).card = H.card := by
  classical
  rw [holeCast, card_image_of_injOn]
  intro a ha b hb hab
  have ha' := mem_range.mp (hH ha)
  have hb' := mem_range.mp (hH hb)
  have h := congrArg ZMod.val hab
  rw [ZMod.val_natCast_of_lt (by omega : a < 2 * k),
    ZMod.val_natCast_of_lt (by omega : b < 2 * k)] at h
  exact h

lemma val_holeShift {h : ℕ} (hh : h ∈ H) (hH : H ⊆ range k) :
    ((h : ZMod (2 * k)) + (k : ZMod (2 * k))).val = h + k := by
  have hk := mem_range.mp (hH hh)
  rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega : h + k < 2 * k)]

lemma disjoint_halfInterval_holeShift {H : Finset ℕ} (hH : H ⊆ range k) :
    Disjoint (halfInterval k) (holeShift k H) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxI hxH
  rw [holeShift, mem_image] at hxH
  rcases hxH with ⟨h, hh, rfl⟩
  have hval := val_holeShift (k := k) (H := H) hh hH
  have hlt := (mem_halfInterval.mp hxI)
  have hk := mem_range.mp (hH hh)
  omega

lemma card_holeShift {H : Finset ℕ} (hH : H ⊆ range k) :
    (holeShift k H).card = H.card := by
  classical
  rw [holeShift, card_image_of_injOn]
  intro a ha b hb hab
  have h := congrArg ZMod.val hab
  rw [val_holeShift ha hH, val_holeShift hb hH] at h
  omega

/-- Removing a subset and adding a disjoint set changes exactly those two sets. -/
lemma symmDiff_sdiff_union_of_subset_disjoint {I C D : Finset G}
    (hC : C ⊆ I) (hD : Disjoint I D) :
    I ∆ ((I \ C) ∪ D) = C ∪ D := by
  classical
  ext x
  have hC' : x ∈ C → x ∈ I := fun h => hC h
  have hD' : x ∈ I → x ∉ D := fun h => (Finset.disjoint_left.mp hD h)
  simp only [mem_symmDiff, mem_union, mem_sdiff]
  aesop

lemma card_symmDiff_halfInterval_swappedHoles {H : Finset ℕ}
    (hH : H ⊆ range k) :
    (halfInterval k ∆ swappedHoles k H).card = 2 * H.card := by
  classical
  have hC := holeCast_subset_halfInterval (k := k) hH
  have hD := disjoint_halfInterval_holeShift (k := k) hH
  have hset : halfInterval k ∆ swappedHoles k H = holeCast k H ∪ holeShift k H := by
    exact symmDiff_sdiff_union_of_subset_disjoint hC hD
  have hCD : Disjoint (holeCast k H) (holeShift k H) := hD.mono_left hC
  rw [hset, card_union_of_disjoint hCD, card_holeCast hH, card_holeShift hH]
  omega

/-- The sharp perturbation estimate for an arbitrary finite swapped-hole set. -/
lemma swappedHoles_boundary_le {H : Finset ℕ} (hH : H ⊆ range k)
    (d : ZMod (2 * k)) :
    boundary (swappedHoles k H) d ≤ boundary (halfInterval k) d + 2 * H.card ∧
      boundary (halfInterval k) d ≤ boundary (swappedHoles k H) d + 2 * H.card := by
  have h := boundary_dist_le_card_symmDiff (swappedHoles k H) (halfInterval k) d
  rw [symmDiff_comm, card_symmDiff_halfInterval_swappedHoles hH] at h
  exact h

lemma mem_image_natCast {S : Finset ℕ} (hS : S ⊆ range (2 * k)) {x : ZMod (2 * k)} :
    x ∈ S.image (fun i : ℕ => (i : ZMod (2 * k))) ↔ x.val ∈ S := by
  classical
  constructor
  · intro hx
    rw [mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hi' : i < 2 * k := mem_range.mp (hS hi)
    rwa [ZMod.val_natCast_of_lt hi']
  · intro hx
    rw [mem_image]
    exact ⟨x.val, hx, ZMod.natCast_zmod_val x⟩

lemma card_image_natCast {S : Finset ℕ} (hS : S ⊆ range (2 * k)) :
    (S.image (fun i : ℕ => (i : ZMod (2 * k)))).card = S.card := by
  classical
  rw [card_image_of_injOn]
  intro a ha b hb hab
  have ha' : a < 2 * k := mem_range.mp (hS ha)
  have hb' : b < 2 * k := mem_range.mp (hS hb)
  have h := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at h

lemma mem_swappedHoles_singleton {h : ℕ} (hh : h < k) {x : ZMod (2 * k)} :
    x ∈ swappedHoles k {h} ↔ (x.val < k ∧ x.val ≠ h) ∨ x.val = h + k := by
  classical
  constructor
  · intro hx
    rw [swappedHoles, mem_union] at hx
    rcases hx with hx | hx
    · rw [mem_sdiff] at hx
      have hxI := mem_halfInterval.mp hx.1
      left
      refine ⟨hxI, ?_⟩
      intro hxval
      apply hx.2
      rw [holeCast, mem_image]
      refine ⟨h, by simp, ?_⟩
      rw [← ZMod.natCast_zmod_val x, hxval]
    · rw [holeShift, mem_image] at hx
      rcases hx with ⟨i, hi, hix⟩
      simp only [mem_singleton] at hi
      subst i
      right
      rw [← hix]
      exact val_holeShift (H := ({h} : Finset ℕ)) (by simp) (by simpa using hh)
  · intro hx
    rw [swappedHoles, mem_union]
    rcases hx with ⟨hxI, hxne⟩ | hxval
    · left
      rw [mem_sdiff]
      refine ⟨mem_halfInterval.mpr hxI, ?_⟩
      intro hxC
      rw [holeCast, mem_image] at hxC
      rcases hxC with ⟨i, hi, hix⟩
      simp only [mem_singleton] at hi
      subst i
      have hval := congrArg ZMod.val hix
      rw [ZMod.val_natCast_of_lt (by omega : h < 2 * k)] at hval
      exact hxne hval.symm
    · right
      rw [holeShift, mem_image]
      refine ⟨h, by simp, ?_⟩
      calc
        (h : ZMod (2 * k)) + (k : ZMod (2 * k)) = ((h + k : ℕ) : ZMod (2 * k)) :=
          (Nat.cast_add h k).symm
        _ = (x.val : ZMod (2 * k)) := by rw [hxval]
        _ = x := ZMod.natCast_zmod_val x

lemma val_add_natCast_of_lt {x : ZMod (2 * k)} {d : ℕ}
    (hd : d < 2 * k) (hxd : x.val + d < 2 * k) :
    (x + (d : ZMod (2 * k))).val = x.val + d := by
  have hdval : (d : ZMod (2 * k)).val = d := ZMod.val_natCast_of_lt hd
  rw [ZMod.val_add_of_lt (by rwa [hdval]), hdval]

lemma val_add_natCast_of_le {x : ZMod (2 * k)} {d : ℕ}
    (hd : d < 2 * k) (hxd : 2 * k ≤ x.val + d) :
    (x + (d : ZMod (2 * k))).val = x.val + d - 2 * k := by
  have hdval : (d : ZMod (2 * k)).val = d := ZMod.val_natCast_of_lt hd
  rw [ZMod.val_add_of_le (by rwa [hdval]), hdval]

lemma val_sub_natCast_of_le {x : ZMod (2 * k)} {d : ℕ}
    (hd : d < 2 * k) (hdx : d ≤ x.val) :
    (x - (d : ZMod (2 * k))).val = x.val - d := by
  have hdval : (d : ZMod (2 * k)).val = d := ZMod.val_natCast_of_lt hd
  have hle : (d : ZMod (2 * k)).val ≤ x.val := by rwa [hdval]
  rw [ZMod.val_sub hle, hdval]

lemma val_sub_natCast_of_lt {x : ZMod (2 * k)} {d : ℕ}
    (hd0 : 0 < d) (hd : d < 2 * k) (hxd : x.val < d) :
    (x - (d : ZMod (2 * k))).val = x.val + (2 * k - d) := by
  have hdval : (d : ZMod (2 * k)).val = d := ZMod.val_natCast_of_lt hd
  have hd0' : (d : ZMod (2 * k)) ≠ 0 := by
    intro h
    have h' := congrArg ZMod.val h
    rw [hdval] at h'
    simp at h'
    omega
  letI : NeZero (d : ZMod (2 * k)) := ⟨hd0'⟩
  have hneg : (-(d : ZMod (2 * k))).val = 2 * k - d := by
    rw [ZMod.val_neg_of_ne_zero, hdval]
  have hx2 := ZMod.val_lt x
  have hsum : x.val + (-(d : ZMod (2 * k))).val < 2 * k := by
    rw [hneg]
    omega
  rw [sub_eq_add_neg, ZMod.val_add_of_lt hsum, hneg]

lemma card_image_range_natCast {n m : ℕ} [NeZero n] (h : m ≤ n) :
    ((Finset.range m).image fun i : ℕ => (i : ZMod n)).card = m := by
  classical
  rw [card_image_of_injOn]
  · exact card_range m
  · intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have h' := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt (by omega : a < n),
      ZMod.val_natCast_of_lt (by omega : b < n)] at h'
    exact h'

lemma sub_not_mem_halfInterval_iff {x d : ZMod (2 * k)}
    (hx : x.val < k) (hd : d.val ≤ k) :
    (x - d ∉ halfInterval k) ↔ x.val < d.val := by
  have hx' := ZMod.val_lt x
  have hd' := ZMod.val_lt d
  constructor
  · intro hnot
    by_contra hle
    have hle' : d.val ≤ x.val := by omega
    apply hnot
    rw [mem_halfInterval, ZMod.val_sub hle']
    omega
  · intro hxd hmem
    rw [mem_halfInterval] at hmem
    have hd0 : d ≠ 0 := by
      intro h
      subst d
      simp at hxd
    letI : NeZero d := ⟨hd0⟩
    have hneg : (-d).val = 2 * k - d.val := ZMod.val_neg_of_ne_zero d
    have hsum : x.val + (-d).val < 2 * k := by
      rw [hneg]
      omega
    have hval : (x - d).val = x.val + (2 * k - d.val) := by
      rw [sub_eq_add_neg, ZMod.val_add_of_lt hsum, hneg]
    rw [hval] at hmem
    omega

/-- For a distance in the first half of the circle, the interval cut is an initial segment. -/
lemma boundary_halfInterval_of_val_le {d : ZMod (2 * k)} (hd : d.val ≤ k) :
    boundary (halfInterval k) d = d.val := by
  classical
  have hset : (halfInterval k).filter (fun a => a - d ∉ halfInterval k) =
      (Finset.range d.val).image fun i : ℕ => (i : ZMod (2 * k)) := by
    ext x
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨hx, hnot⟩
      rw [mem_halfInterval] at hx
      have hxd := (sub_not_mem_halfInterval_iff hx hd).mp hnot
      exact ⟨x.val, hxd, ZMod.natCast_zmod_val x⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < 2 * k := by
        have := ZMod.val_lt d
        omega
      have hival : ((i : ZMod (2 * k))).val = i := ZMod.val_natCast_of_lt hi'
      constructor
      · rw [mem_halfInterval, hival]
        omega
      · apply (sub_not_mem_halfInterval_iff (x := (i : ZMod (2 * k))) (d := d)
          (by rw [hival]; omega) hd).mpr
        rw [hival]
        exact hi
  rw [boundary, hset, card_image_range_natCast (by
    have := ZMod.val_lt d
    omega : d.val ≤ 2 * k)]

/-- The boundary cut of a half-interval is its circular distance from zero. -/
lemma boundary_halfInterval (d : ZMod (2 * k)) :
    boundary (halfInterval k) d = circularDist d := by
  by_cases hd : d.val ≤ k
  · rw [boundary_halfInterval_of_val_le hd, circularDist,
      ZMod.valMinAbs_natAbs_eq_min, min_eq_left (by
        have := ZMod.val_lt d
        omega : d.val ≤ 2 * k - d.val)]
  · have hd0 : d ≠ 0 := by
      intro h
      subst d
      simp at hd
    letI : NeZero d := ⟨hd0⟩
    have hneg : (-d).val = 2 * k - d.val := ZMod.val_neg_of_ne_zero d
    have hle : (-d).val ≤ k := by
      rw [hneg]
      have := ZMod.val_lt d
      omega
    rw [← boundary_neg (halfInterval k) d, boundary_halfInterval_of_val_le hle,
      hneg, circularDist, ZMod.valMinAbs_natAbs_eq_min,
      min_eq_right (by
        have := ZMod.val_lt d
        omega : 2 * k - d.val ≤ d.val)]

/-- Exact two-sided boundary-cut perturbation bound for arbitrary finite hole sets. -/
lemma swappedHoles_boundary_circularDist {H : Finset ℕ} (hH : H ⊆ range k)
    (d : ZMod (2 * k)) :
    boundary (swappedHoles k H) d ≤ circularDist d + 2 * H.card ∧
      circularDist d ≤ boundary (swappedHoles k H) d + 2 * H.card := by
  simpa only [boundary_halfInterval] using swappedHoles_boundary_le hH d

lemma card_swappedHoles {H : Finset ℕ} (hH : H ⊆ range k) :
    (swappedHoles k H).card = k := by
  classical
  have hC := holeCast_subset_halfInterval (k := k) hH
  have hD := disjoint_halfInterval_holeShift (k := k) hH
  have hdisj : Disjoint (halfInterval k \ holeCast k H) (holeShift k H) :=
    hD.mono_left sdiff_subset
  rw [swappedHoles, card_union_of_disjoint hdisj, card_sdiff_of_subset hC,
    card_halfInterval, card_holeCast hH, card_holeShift hH]
  have hcard := card_le_card hC
  rw [card_halfInterval, card_holeCast hH] at hcard
  omega

lemma circularDist_natCast {e : ℕ} (he : e ≤ k) :
    circularDist (e : ZMod (2 * k)) = e := by
  rw [circularDist, ZMod.valMinAbs_natCast_of_le_half (by omega : e ≤ (2 * k) / 2)]
  simp

lemma circularDist_eq_natCast_iff {e : ℕ} (he : e ≤ k) (d : ZMod (2 * k)) :
    circularDist d = e ↔ d = (e : ZMod (2 * k)) ∨ d = -(e : ZMod (2 * k)) := by
  constructor
  · intro h
    have hdist : d.valMinAbs.natAbs = (e : ZMod (2 * k)).valMinAbs.natAbs := by
      change circularDist d = circularDist (e : ZMod (2 * k))
      rw [circularDist_natCast he]
      exact h
    exact ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs.mp hdist
  · rintro (rfl | rfl)
    · exact circularDist_natCast he
    · have hneg := ZMod.natAbs_valMinAbs_neg (n := 2 * k) (e : ZMod (2 * k))
      change circularDist (-(e : ZMod (2 * k))) = circularDist (e : ZMod (2 * k)) at hneg
      rw [hneg, circularDist_natCast he]

/-! **Large circular distance excludes stabilizers.**  An affine stabilizer
with multiplier `v` gives `∂_{A_H}(v) = ∂_{A_H}(1)`, while the perturbation
estimate bounds `∂_{A_H}(v)` below by the circular distance minus `2|H|`.
When that distance is large enough, this contradicts the small value at
`1`. -/

/-! ## Natural-representative and unit helpers needed later -/

lemma val_natCast_sub_of_le {c : ℕ} {x : ZMod (2 * k)}
    (hc : c < 2 * k) (h : x.val ≤ c) :
    ((c : ZMod (2 * k)) - x).val = c - x.val := by
  have hcval : (c : ZMod (2 * k)).val = c := ZMod.val_natCast_of_lt hc
  rw [ZMod.val_sub (by rwa [hcval]), hcval]

lemma val_natCast_sub_of_lt {c : ℕ} {x : ZMod (2 * k)}
    (hc : c < 2 * k) (h : c < x.val) :
    ((c : ZMod (2 * k)) - x).val = c + (2 * k - x.val) := by
  have hsub := val_sub_natCast_of_le (k := k) (x := x) (d := c) hc (by omega)
  have hne : x - (c : ZMod (2 * k)) ≠ 0 := by
    intro hzero
    have hv := congrArg ZMod.val hzero
    rw [hsub] at hv
    simp at hv
    omega
  letI : NeZero (x - (c : ZMod (2 * k))) := ⟨hne⟩
  have hneg := ZMod.val_neg_of_ne_zero (x - (c : ZMod (2 * k)))
  rw [show (c : ZMod (2 * k)) - x = -(x - (c : ZMod (2 * k))) by abel, hneg, hsub]
  have hx2 := ZMod.val_lt x
  omega

lemma unit_one_ne_neg_one (hk : 2 ≤ k) : (1 : (ZMod (2 * k))ˣ) ≠ -1 := by
  intro h
  have hv := congrArg (fun w : (ZMod (2 * k))ˣ => (w : ZMod (2 * k))) h
  simp only [Units.val_one, Units.val_neg] at hv
  have h2 : (2 : ZMod (2 * k)) = 0 := by linear_combination hv
  have hd : (2 * k : ℤ) ∣ (2 : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (2 : ℤ) (2 * k)).mp
    simpa using h2
  have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) hd
  omega

/-! ## Membership lemmas for swapped-hole sets -/

lemma repair_mem_swappedHoles {H : Finset ℕ} (hH : H ⊆ range k)
    (x : ZMod (2 * k)) :
    x ∈ swappedHoles k H ↔
      (x.val < k ∧ x.val ∉ H) ∨ (k ≤ x.val ∧ x.val - k ∈ H) := by
  have hc : x ∈ holeCast k H ↔ x.val ∈ H :=
    mem_image_natCast (by intro h hh; have := mem_range.mp (hH hh); exact mem_range.mpr (by omega))
  have hs : x ∈ holeShift k H ↔ k ≤ x.val ∧ x.val - k ∈ H := by
    constructor
    · rintro hx
      obtain ⟨h, hh, he⟩ := mem_image.mp hx
      have hv := val_holeShift (k := k) hh hH
      rw [he] at hv
      refine ⟨by omega, ?_⟩
      have : x.val - k = h := by omega
      rwa [this]
    · rintro ⟨hxk, hxH⟩
      apply mem_image.mpr
      refine ⟨x.val - k, hxH, ?_⟩
      rw [← Nat.cast_add, Nat.sub_add_cancel hxk, ZMod.natCast_zmod_val]
  simp only [swappedHoles, mem_union, mem_sdiff, mem_halfInterval, hc, hs]

lemma repair_mem_swappedHoles_nat {H : Finset ℕ} (hH : H ⊆ range k)
    {x : ℕ} (hx : x < 2 * k) :
    (x : ZMod (2 * k)) ∈ swappedHoles k H ↔
      (x < k ∧ x ∉ H) ∨ (k ≤ x ∧ x - k ∈ H) := by
  rw [repair_mem_swappedHoles hH, ZMod.val_natCast_of_lt hx]

end ZModHoles

end PuncturedIntervalSumsets



/-! ## Local swapped-set construction and reflection helpers -/

open Finset

namespace PuncturedIntervalSumsets

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Local copy of the general swapped-set construction. -/
def swappedLocal (I H : Finset G) (t : G) : Finset G :=
  (I \ H) ∪ H.image (fun h => h + t)

lemma mem_swappedLocal {I H : Finset G} {t : G} (_ht : t + t = 0)
    (hI : ∀ x, x ∈ I ↔ x + t ∉ I) (hH : H ⊆ I) (x : G) :
    x ∈ swappedLocal I H t ↔ (x ∈ I ∧ x ∉ H) ∨ (x ∉ I ∧ x - t ∈ H) := by
  classical
  simp only [swappedLocal, mem_union, mem_sdiff, mem_image]
  constructor
  · rintro (⟨hxI, hxH⟩ | ⟨h, hh, rfl⟩)
    · exact Or.inl ⟨hxI, hxH⟩
    · have hnot : h + t ∉ I := (hI h).mp (hH hh)
      exact Or.inr ⟨hnot, by simpa using hh⟩
  · rintro (⟨hxI, hxH⟩ | ⟨hxI, hxH⟩)
    · exact Or.inl ⟨hxI, hxH⟩
    · exact Or.inr ⟨x - t, hxH, by abel⟩

lemma mem_swappedLocal_add {I H : Finset G} {t : G} (ht : t + t = 0)
    (hI : ∀ x, x ∈ I ↔ x + t ∉ I) (hH : H ⊆ I) (x : G) :
    x ∈ swappedLocal I H t ↔ x + t ∉ swappedLocal I H t := by
  classical
  rw [mem_swappedLocal ht hI hH, mem_swappedLocal ht hI hH]
  have hxt : x + t + t = x := by
    calc x + t + t = x + (t + t) := by abel
      _ = x := by rw [ht, add_zero]
  by_cases hxI : x ∈ I
  · have hxtI : x + t ∉ I := (hI x).mp hxI
    simp only [hxI, hxtI, true_and, false_and, not_false_eq_true, or_false,
      false_or, not_true_eq_false]
    have hsub : x + t - t = x := by abel
    rw [hsub]
  · have hxtI : x + t ∈ I := by
      by_contra hn
      exact hxI ((hI x).mpr hn)
    simp only [hxI, hxtI, false_and, true_and, not_true_eq_false, false_or,
      or_false, not_false_eq_true, not_not]
    have heq : x - t = x + t := by
      calc x - t = x + t - (t + t) := by abel
        _ = x + t := by rw [ht, sub_zero]
    rw [heq]

lemma image_swappedLocal_add_eq_compl {I H : Finset G} {t : G} (ht : t + t = 0)
    (hI : ∀ x, x ∈ I ↔ x + t ∉ I) (hH : H ⊆ I) :
    (swappedLocal I H t).image (fun x => x + t) = Finset.univ \ swappedLocal I H t := by
  classical
  ext x
  simp only [mem_image, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (mem_swappedLocal_add ht hI hH a).mp ha
  · intro hx
    refine ⟨x - t, ?_, by abel⟩
    apply (mem_swappedLocal_add ht hI hH (x - t)).mpr
    simpa using hx

variable {k : ℕ} [NeZero (2 * k)]

lemma halfInterval_add_k_not_iff (x : ZMod (2 * k)) :
    x ∈ halfInterval k ↔ x + (k : ZMod (2 * k)) ∉ halfInterval k := by
  have hkpos : 0 < k := halfInterval_pos
  have hk2 : k < 2 * k := by omega
  have hxlt : x.val < 2 * k := ZMod.val_lt x
  rw [mem_halfInterval, mem_halfInterval]
  by_cases hx : x.val < k
  · constructor
    · intro _
      have hval : (x + (k : ZMod (2 * k))).val = x.val + k :=
        val_add_natCast_of_lt hk2 (by omega)
      omega
    · intro _
      exact hx
  · have hxk : k ≤ x.val := by omega
    have hval : (x + (k : ZMod (2 * k))).val = x.val + k - 2 * k :=
      val_add_natCast_of_le hk2 (by omega)
    constructor
    · intro h; omega
    · intro _; omega

lemma swappedHoles_eq_swappedLocal (H : Finset ℕ) (_hH : H ⊆ Finset.range k) :
    swappedHoles k H = swappedLocal (halfInterval k) (holeCast k H) (k : ZMod (2 * k)) := by
  ext x
  simp only [swappedHoles, swappedLocal, holeShift, holeCast, mem_union, mem_sdiff, mem_image]
  constructor
  · rintro (h1 | ⟨h, hh, rfl⟩)
    · exact Or.inl h1
    · refine Or.inr ⟨(h : ZMod (2 * k)), ⟨h, hh, rfl⟩, rfl⟩
  · rintro (h1 | ⟨y, ⟨h, hh, hy⟩, hyx⟩)
    · exact Or.inl h1
    · refine Or.inr ⟨h, hh, ?_⟩
      rw [← hy] at hyx
      exact hyx

lemma comp_swappedHoles_eq_shift (H : Finset ℕ) (hH : H ⊆ Finset.range k) :
    (swappedHoles k H)ᶜ =
      (swappedHoles k H).image (fun x : ZMod (2 * k) => x + (k : ZMod (2 * k))) := by
  classical
  rw [swappedHoles_eq_swappedLocal H hH]
  have hI : ∀ x : ZMod (2 * k), x ∈ halfInterval k ↔
      x + (k : ZMod (2 * k)) ∉ halfInterval k := halfInterval_add_k_not_iff
  have hHsub : holeCast k H ⊆ halfInterval k := holeCast_subset_halfInterval hH
  have hkadd : (k : ZMod (2 * k)) + (k : ZMod (2 * k)) = 0 := by
    rw [← Nat.cast_add]
    have h2 : k + k = 2 * k := by omega
    rw [h2]
    exact ZMod.natCast_self (2 * k)
  have h := image_swappedLocal_add_eq_compl (G := ZMod (2 * k))
    (I := halfInterval k) (H := holeCast k H) (t := (k : ZMod (2 * k))) hkadd hI hHsub
  exact h.symm

end PuncturedIntervalSumsets

namespace PuncturedIntervalSumsets

variable {k : ℕ} [NeZero (2 * k)]

lemma unit_mul_k_eq_k (v : (ZMod (2 * k))ˣ) :
    (v : ZMod (2 * k)) * (k : ZMod (2 * k)) = (k : ZMod (2 * k)) := by
  have hkpos : 0 < k := halfInterval_pos
  let x : ZMod (2 * k) := (v : ZMod (2 * k)) * (k : ZMod (2 * k))
  have h2x : x + x = 0 := by
    dsimp [x]
    calc
      (v : ZMod (2 * k)) * (k : ZMod (2 * k)) +
          (v : ZMod (2 * k)) * (k : ZMod (2 * k))
          = (v : ZMod (2 * k)) * ((k : ZMod (2 * k)) + (k : ZMod (2 * k))) := by ring
      _ = 0 := by
        have hk2 : (k : ZMod (2 * k)) + (k : ZMod (2 * k)) = 0 := by
          rw [← Nat.cast_add]
          have h : k + k = 2 * k := by omega
          rw [h]
          exact ZMod.natCast_self (2 * k)
        rw [hk2, mul_zero]
  have hneg : -x = x := by
    rw [neg_eq_iff_add_eq_zero]
    exact h2x
  have hcases := (ZMod.neg_eq_self_iff x).mp hneg
  rcases hcases with hx0 | hxval
  · exfalso
    have hxzero : x = 0 := hx0
    have hv : ((v⁻¹ : (ZMod (2 * k))ˣ) : ZMod (2 * k)) * (v : ZMod (2 * k)) = 1 := by
      simpa using congrArg (fun u : (ZMod (2 * k))ˣ => (u : ZMod (2 * k))) v.inv_mul
    have hk0 : (k : ZMod (2 * k)) = 0 := by
      calc
        (k : ZMod (2 * k)) = 1 * (k : ZMod (2 * k)) := by rw [one_mul]
        _ = (((v⁻¹ : (ZMod (2 * k))ˣ) : ZMod (2 * k)) * (v : ZMod (2 * k))) *
              (k : ZMod (2 * k)) := by rw [hv]
        _ = ((v⁻¹ : (ZMod (2 * k))ˣ) : ZMod (2 * k)) * x := by
              dsimp [x]; rw [mul_assoc]
        _ = 0 := by rw [hxzero, mul_zero]
    have hval := congrArg ZMod.val hk0
    rw [ZMod.val_natCast_of_lt (by omega : k < 2 * k), ZMod.val_zero] at hval
    omega
  · dsimp [x] at hxval ⊢
    have hvalk : ((v : ZMod (2 * k)) * (k : ZMod (2 * k))).val = k := by omega
    calc
      (v : ZMod (2 * k)) * (k : ZMod (2 * k))
          = ((((v : ZMod (2 * k)) * (k : ZMod (2 * k))).val : ℕ) : ZMod (2 * k)) :=
              (ZMod.natCast_zmod_val _).symm
      _ = ((k : ℕ) : ZMod (2 * k)) := by rw [hvalk]

/-! **Extreme representation counts yield symmetries.**  If
`r_{A+v·comp A}(λ)` is `0` or `|A|`, the equality case in the
representation expansion forces `λ - v·comp A` to be `comp A` or `A`, which
produces an affine automorphism of `A` with linear part `-v`. -/

lemma reflection_eq_of_repCount_eq_card {A B : Finset (ZMod (2 * k))} {lam : ZMod (2 * k)}
    (hBcard : B.card = A.card)
    (hrep : representationCount A B lam = A.card) :
    B = A.image (fun a => lam - a) := by
  classical
  let P : Finset ((ZMod (2 * k)) × (ZMod (2 * k))) :=
    (A ×ˢ B).filter (fun p => p.1 + p.2 = lam)
  have hPcard : P.card = A.card := by simpa [P, representationCount] using hrep
  have hinj : Set.InjOn Prod.fst (P : Set ((ZMod (2 * k)) × (ZMod (2 * k)))) := by
    intro p hp q hq hpq
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
    rcases p with ⟨a, b⟩
    rcases q with ⟨a', b'⟩
    simp only at hpq
    subst a'
    have hb : a + b = a + b' := hp.2.trans hq.2.symm
    have hbeq : b = b' := add_left_cancel hb
    subst b'
    rfl
  have hfstcard : (P.image Prod.fst).card = A.card := by
    rw [Finset.card_image_of_injOn hinj, hPcard]
  have hfstsub : P.image Prod.fst ⊆ A := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hfsteq : P.image Prod.fst = A := by
    exact Finset.eq_of_subset_of_card_le hfstsub (le_of_eq hfstcard.symm)
  have hsub : A.image (fun a => lam - a) ⊆ B := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    have ain : a ∈ P.image Prod.fst := by rw [hfsteq]; exact ha
    rcases Finset.mem_image.mp ain with ⟨p, hp, hpfirst⟩
    rcases p with ⟨a', b'⟩
    simp only at hpfirst
    subst a'
    have hpf : a + b' = lam := (Finset.mem_filter.mp hp).2
    have hb' : b' = lam - a := by
      rw [eq_sub_iff_add_eq]
      simpa [add_comm] using hpf
    rw [← hb']
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  have hcardref : (A.image (fun a => lam - a)).card = B.card := by
    rw [Finset.card_image_of_injective]
    · exact hBcard.symm
    · intro x y hxy
      have := congrArg (fun z => lam - z) hxy
      simpa using this
  exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcardref.symm)).symm

end PuncturedIntervalSumsets

/-!
# Chapter 9. Real-analytic estimates and punctured thresholds

*Source module: `Block4TrigInequalities.lean`.*

This is the analytic engine of the paper.  Put `θ_k = π/(2k)`.  The
punctured-interval criterion is

  cos(s θ_k) / sin(θ_k) - 1 / sin(3 θ_k) > 2s.

Writing `x = θ_k ≤ π/12`, the proof factors `sin(3x)` and uses
`cos(sx) > 1 - s²x²/2` together with
`1/(3 - 4 sin²x) < 1/3 + x²/2`; the resulting quadratic inequality is
solved by the closed-form

  k₀(s) = (π/4)(3s + √(12s² + 3)).

The remainder of the chapter records the shared root-of-unity and
circular-frequency notation (`zeta`, `freqDist`) and the related helper
lemmas used in the later hole-perturbation chapters.  Everything here is
pure real and complex analysis.
-/


/-!
# Block 4: trigonometric inequalities

This module isolates and proves the real-analytic inequalities used in the
paper's closed-form punctured-interval threshold and hole-separation
estimates.  Everything is stated over `ℝ` and uses only Mathlib's `Real`
trigonometric bounds, so the file compiles independently of the finite
combinatorial development.
-/

namespace PuncturedIntervalSumsets

noncomputable section

/-- The basic angle `θ_k = π / (2k)` used throughout the Fourier estimates. -/
def theta (k : ℕ) : ℝ := Real.pi / (2 * (k : ℝ))

/-- The punctured-interval criterion from the paper (equation (eq:punctured-criterion)). -/
def puncturedCriterion (s k : ℕ) : Prop :=
  Real.cos ((s : ℝ) * theta k) / Real.sin (theta k) -
      1 / Real.sin (3 * theta k) > 2 * (s : ℝ)

/-- The closed-form sufficient threshold `k₀(s)` in Theorem `thm:punctured-threshold`. -/
def k0 (s : ℕ) : ℝ :=
  Real.pi / 4 * (3 * (s : ℝ) + Real.sqrt (12 * (s : ℝ) ^ 2 + 3))

/-- Auxiliary bound: for `0 < x ≤ π/12`, one has `sin² x < 1/12`. -/
lemma sin_sq_lt_one_twelfth {x : ℝ} (hx0 : 0 < x) (hxle : x ≤ Real.pi / 12) :
    Real.sin x ^ 2 < (1 : ℝ) / 12 := by
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by nlinarith [Real.pi_pos, hxle])
  have hsin_lt : Real.sin x < x := Real.sin_lt hx0
  have hsin_sq_lt_x_sq : Real.sin x ^ 2 < x ^ 2 := by
    exact sq_lt_sq.mpr (by
      rw [abs_of_pos hsin_pos, abs_of_pos hx0]
      exact hsin_lt)
  have hx_sq_le : x ^ 2 ≤ (Real.pi / 12) ^ 2 :=
    pow_le_pow_left₀ hx0.le hxle 2
  have hpi_sq : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by
    exact sq_lt_sq.mpr (by
      rw [abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3.15)]
      exact Real.pi_lt_d2)
  norm_num at hpi_sq
  have hx_sq_lt : (Real.pi / 12) ^ 2 < (1 : ℝ) / 12 := by
    nlinarith [hpi_sq]
  linarith

/-- Auxiliary positivity: `3 - 4 sin² x > 0` on `0 < x ≤ π/12`. -/
lemma three_sub_four_sin_sq_pos {x : ℝ} (hx0 : 0 < x) (hxle : x ≤ Real.pi / 12) :
    0 < 3 - 4 * Real.sin x ^ 2 := by
  have hs := sin_sq_lt_one_twelfth hx0 hxle
  linarith

/-- The rational bound `1/(3 - 4 sin² x) < 1/3 + x²/2` on `(0, π/12]`. -/
lemma inv_three_sub_four_sin_sq_lt {x : ℝ} (hx0 : 0 < x)
    (hxle : x ≤ Real.pi / 12) :
    1 / (3 - 4 * Real.sin x ^ 2) < 1 / 3 + x ^ 2 / 2 := by
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by nlinarith [Real.pi_pos, hxle])
  have hsin_sq_pos : 0 < Real.sin x ^ 2 := pow_pos hsin_pos 2
  have hsin_lt : Real.sin x < x := Real.sin_lt hx0
  have hsin_sq_lt_x_sq : Real.sin x ^ 2 < x ^ 2 := by
    exact sq_lt_sq.mpr (by
      rw [abs_of_pos hsin_pos, abs_of_pos hx0]
      exact hsin_lt)
  have hsin_sq_lt : Real.sin x ^ 2 < (1 : ℝ) / 12 :=
    sin_sq_lt_one_twelfth hx0 hxle
  have hden_gt : (8 : ℝ) / 3 < 3 - 4 * Real.sin x ^ 2 := by
    linarith
  have hden_pos : 0 < 3 - 4 * Real.sin x ^ 2 := by linarith
  have hcoef : 4 / (3 * (3 - 4 * Real.sin x ^ 2)) < (1 : ℝ) / 2 := by
    rw [div_lt_iff₀ (by positivity : 0 < 3 * (3 - 4 * Real.sin x ^ 2))]
    nlinarith
  have hfrac : 4 * Real.sin x ^ 2 / (3 * (3 - 4 * Real.sin x ^ 2)) <
      (1 / 2 : ℝ) * Real.sin x ^ 2 := by
    calc
      4 * Real.sin x ^ 2 / (3 * (3 - 4 * Real.sin x ^ 2))
          = (4 / (3 * (3 - 4 * Real.sin x ^ 2))) * Real.sin x ^ 2 := by ring
      _ < (1 / 2 : ℝ) * Real.sin x ^ 2 :=
          mul_lt_mul_of_pos_right hcoef hsin_sq_pos
  have hfrac2 : (1 / 2 : ℝ) * Real.sin x ^ 2 < (1 / 2 : ℝ) * x ^ 2 :=
    mul_lt_mul_of_pos_left hsin_sq_lt_x_sq (by norm_num)
  have hid : 1 / (3 - 4 * Real.sin x ^ 2) =
      1 / 3 + 4 * Real.sin x ^ 2 / (3 * (3 - 4 * Real.sin x ^ 2)) := by
    field_simp [hden_pos.ne']
    ring
  calc
    1 / (3 - 4 * Real.sin x ^ 2)
        = 1 / 3 + 4 * Real.sin x ^ 2 / (3 * (3 - 4 * Real.sin x ^ 2)) := hid
    _ < 1 / 3 + (1 / 2 : ℝ) * Real.sin x ^ 2 := by linarith
    _ < 1 / 3 + x ^ 2 / 2 := by linarith

/-- Combining `cos u > 1 - u²/2` with the previous rational bound gives the
lower estimate for the bracketed numerator. -/
lemma cos_sub_inv_lower_bound {x : ℝ} (hx0 : 0 < x) (hxle : x ≤ Real.pi / 12)
    (s : ℕ) (hs : 1 ≤ s) :
    Real.cos ((s : ℝ) * x) - 1 / (3 - 4 * Real.sin x ^ 2) >
      2 / 3 - (((s : ℝ) ^ 2 + 1) / 2) * x ^ 2 := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hsx_ne : (s : ℝ) * x ≠ 0 := (mul_pos hsR hx0).ne'
  have hcos := Real.one_sub_sq_div_two_lt_cos hsx_ne
  have hinv := inv_three_sub_four_sin_sq_lt hx0 hxle
  have hraw :
      Real.cos ((s : ℝ) * x) - 1 / (3 - 4 * Real.sin x ^ 2) >
        (1 - ((s : ℝ) * x) ^ 2 / 2) - (1 / 3 + x ^ 2 / 2) := by
    linarith
  have heq :
      (1 - ((s : ℝ) * x) ^ 2 / 2) - (1 / 3 + x ^ 2 / 2) =
        2 / 3 - (((s : ℝ) ^ 2 + 1) / 2) * x ^ 2 := by
    ring
  rwa [heq] at hraw

/-- The polynomial expression obtained after clearing denominators in the
threshold inequality is nonnegative above `k₀(s)`. -/
lemma poly_nonneg_of_ge_k0 (s : ℕ) {k : ℕ} (hk : k0 s ≤ (k : ℝ)) :
    0 ≤ 16 * (k : ℝ) ^ 2 - 24 * Real.pi * (s : ℝ) * (k : ℝ) -
      3 * Real.pi ^ 2 * ((s : ℝ) ^ 2 + 1) := by
  let sr : ℝ := s
  let kr : ℝ := k
  let a : ℝ := 3 * Real.pi * sr / 4
  let b : ℝ := Real.pi * Real.sqrt (12 * sr ^ 2 + 3) / 4
  have hk0 : k0 s = a + b := by
    simp [k0, a, b, sr]
    ring
  have hkab : a + b ≤ kr := by
    have hk' : k0 s ≤ kr := by simpa [kr] using hk
    linarith
  have hb_nonneg : 0 ≤ b := by
    dsimp [b]
    positivity
  have h1 : 0 ≤ kr - a - b := by linarith
  have h2 : 0 ≤ kr - a + b := by linarith
  have hprod : 0 ≤ (kr - a - b) * (kr - a + b) := mul_nonneg h1 h2
  have hdiff : 0 ≤ (kr - a) ^ 2 - b ^ 2 := by
    nlinarith [hprod]
  have hb_sq : b ^ 2 = Real.pi ^ 2 * (12 * sr ^ 2 + 3) / 16 := by
    dsimp [b]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hexp :
      16 * ((kr - a) ^ 2 - b ^ 2) =
        16 * kr ^ 2 - 24 * Real.pi * sr * kr -
          3 * Real.pi ^ 2 * (sr ^ 2 + 1) := by
    dsimp [a]
    rw [hb_sq]
    ring
  have hfinal :
      0 ≤ 16 * kr ^ 2 - 24 * Real.pi * sr * kr -
        3 * Real.pi ^ 2 * (sr ^ 2 + 1) := by
    rw [← hexp]
    exact mul_nonneg (by norm_num) hdiff
  simpa [sr, kr] using hfinal

/-- `k₀(s) > 5` for every `s ≥ 1`. -/
lemma k0_gt_five (s : ℕ) (hs : 1 ≤ s) : 5 < k0 s := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hrad : (15 : ℝ) ≤ 12 * (s : ℝ) ^ 2 + 3 := by
    nlinarith [sq_nonneg ((s : ℝ) - 1)]
  have hsqrt_le : Real.sqrt 15 ≤ Real.sqrt (12 * (s : ℝ) ^ 2 + 3) :=
    Real.sqrt_le_sqrt hrad
  have hsqrt15 : (3.4 : ℝ) < Real.sqrt 15 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 3.4)]
    norm_num
  have hthree : (3 : ℝ) ≤ 3 * (s : ℝ) := by nlinarith
  have hinside : (6.4 : ℝ) < 3 * (s : ℝ) + Real.sqrt (12 * (s : ℝ) ^ 2 + 3) := by
    linarith
  have hinside_pos : 0 < 3 * (s : ℝ) + Real.sqrt (12 * (s : ℝ) ^ 2 + 3) := by
    linarith
  have hprod1 :
      (3.14 : ℝ) * (3 * (s : ℝ) + Real.sqrt (12 * (s : ℝ) ^ 2 + 3)) <
        Real.pi * (3 * (s : ℝ) + Real.sqrt (12 * (s : ℝ) ^ 2 + 3)) :=
    mul_lt_mul_of_pos_right Real.pi_gt_d2 hinside_pos
  have hprod2 :
      (3.14 : ℝ) * 6.4 <
        (3.14 : ℝ) * (3 * (s : ℝ) + Real.sqrt (12 * (s : ℝ) ^ 2 + 3)) :=
    mul_lt_mul_of_pos_left hinside (by norm_num)
  have hprod :
      (3.14 : ℝ) * 6.4 <
        Real.pi * (3 * (s : ℝ) + Real.sqrt (12 * (s : ℝ) ^ 2 + 3)) :=
    lt_trans hprod2 hprod1
  have hfinal :
      (5 : ℝ) < Real.pi / 4 *
        (3 * (s : ℝ) + Real.sqrt (12 * (s : ℝ) ^ 2 + 3)) := by
    nlinarith
  simpa [k0] using hfinal

/-! **The closed-form threshold.**  Put `x = π/(2k)`.  The hypothesis
`k ≥ k₀(s)` forces `k ≥ 6`, hence `0 < x ≤ π/12`.  From
`sin(3x) = sin x (3 - 4 sin²x)`, the criterion is equivalent to a lower
bound for `(1/sin x)(cos(sx) - 1/(3-4 sin²x))`; the estimates
`cos(sx) > 1 - s²x²/2` and `1/(3-4 sin²x) < 1/3 + x²/2` reduce it to the
quadratic inequality whose positive root is `k₀(s)`. -/

/-- Closed-form threshold: for every `s ≥ 1` and integer `k ≥ k₀(s)`, the
punctured-interval criterion `(eq:punctured-criterion)` holds. -/
theorem punctured_threshold (s : ℕ) (hs : 1 ≤ s) (k : ℕ)
    (hk : k0 s ≤ (k : ℝ)) : puncturedCriterion s k := by
  let x : ℝ := theta k
  have hk5 : (5 : ℝ) < (k : ℝ) := lt_of_lt_of_le (k0_gt_five s hs) hk
  have hk_gt5 : 5 < k := by exact_mod_cast hk5
  have hk_ge6 : 6 ≤ k := by omega
  have hk_pos_nat : 0 < k := by omega
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hx0 : 0 < x := by
    dsimp [x, theta]
    positivity
  have hxle : x ≤ Real.pi / 12 := by
    dsimp [x, theta]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 12)]
    have hk6R : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge6
    nlinarith [Real.pi_pos, hk6R]
  have hsR_pos : 0 < (s : ℝ) := by
    exact_mod_cast (show 0 < s by omega)
  have hB := cos_sub_inv_lower_bound hx0 hxle s hs
  have hpoly := poly_nonneg_of_ge_k0 s hk
  have hcoef_pos : 0 < 24 * (k : ℝ) ^ 2 := by positivity
  have hpoly_eq :
      24 * (k : ℝ) ^ 2 *
          ((2 / 3 - (((s : ℝ) ^ 2 + 1) / 2) * x ^ 2) - 2 * (s : ℝ) * x) =
        16 * (k : ℝ) ^ 2 - 24 * Real.pi * (s : ℝ) * (k : ℝ) -
          3 * Real.pi ^ 2 * ((s : ℝ) ^ 2 + 1) := by
    dsimp [x, theta]
    field_simp [hk_pos.ne']
    ring
  have hdelta :
      0 ≤ (2 / 3 - (((s : ℝ) ^ 2 + 1) / 2) * x ^ 2) - 2 * (s : ℝ) * x := by
    apply nonneg_of_mul_nonneg_right _ hcoef_pos
    rwa [hpoly_eq]
  have hB_gt : 2 * (s : ℝ) * x <
      Real.cos ((s : ℝ) * x) - 1 / (3 - 4 * Real.sin x ^ 2) := by
    exact lt_of_le_of_lt (by linarith [hdelta]) hB
  have hsinx_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by nlinarith [Real.pi_pos, hxle])
  have hsinx_lt : Real.sin x < x := Real.sin_lt hx0
  have hB_gt_sin :
      2 * (s : ℝ) * Real.sin x <
        Real.cos ((s : ℝ) * x) - 1 / (3 - 4 * Real.sin x ^ 2) := by
    have hmul : 2 * (s : ℝ) * Real.sin x < 2 * (s : ℝ) * x :=
      mul_lt_mul_of_pos_left hsinx_lt (by positivity)
    linarith [hB_gt, hmul]
  have hd_pos : 0 < 3 - 4 * Real.sin x ^ 2 :=
    three_sub_four_sin_sq_pos hx0 hxle
  have hsin3 :
      Real.sin (3 * x) = Real.sin x * (3 - 4 * Real.sin x ^ 2) := by
    rw [Real.sin_three_mul]
    ring
  have hcrit_eq :
      Real.cos ((s : ℝ) * x) / Real.sin x - 1 / Real.sin (3 * x) =
        (Real.cos ((s : ℝ) * x) - 1 / (3 - 4 * Real.sin x ^ 2)) /
          Real.sin x := by
    rw [hsin3]
    field_simp [hsinx_pos.ne', hd_pos.ne']
  have hquot :
      2 * (s : ℝ) <
        (Real.cos ((s : ℝ) * x) - 1 / (3 - 4 * Real.sin x ^ 2)) /
          Real.sin x := by
    rw [lt_div_iff₀ hsinx_pos]
    exact hB_gt_sin
  have hfinal :
      Real.cos ((s : ℝ) * x) / Real.sin x - 1 / Real.sin (3 * x) >
        2 * (s : ℝ) := by
    rw [hcrit_eq]
    exact hquot
  simpa [puncturedCriterion, theta, x] using hfinal

/-- The weaker-looking explicit sufficient bound stated in the paper after
`k₀(s)`. -/
theorem punctured_threshold_explicit (s : ℕ) (hs : 1 ≤ s) (k : ℕ)
    (hk : Real.pi * (3 + 2 * Real.sqrt 3) / 4 * (s : ℝ) +
        Real.pi * Real.sqrt 3 / (16 * (s : ℝ)) ≤ (k : ℝ)) :
    puncturedCriterion s k := by
  apply punctured_threshold s hs k
  have hs_pos : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hsqrt_bound :
      Real.sqrt (12 * (s : ℝ) ^ 2 + 3) ≤
        2 * Real.sqrt 3 * (s : ℝ) + Real.sqrt 3 / (4 * (s : ℝ)) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have hsq_rhs :
          (2 * Real.sqrt 3 * (s : ℝ) + Real.sqrt 3 / (4 * (s : ℝ))) ^ 2 =
            12 * (s : ℝ) ^ 2 + 3 + 3 / (16 * (s : ℝ) ^ 2) := by
        have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
        have h3 : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
        ring_nf
        rw [h3]
        field_simp [hs_ne]
        ring
      have hgap : (0 : ℝ) < 3 / (16 * (s : ℝ) ^ 2) := by positivity
      nlinarith [hsq_rhs, hgap]
  have hk0_le :
      k0 s ≤ Real.pi * (3 + 2 * Real.sqrt 3) / 4 * (s : ℝ) +
        Real.pi * Real.sqrt 3 / (16 * (s : ℝ)) := by
    dsimp [k0]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_bound
      (by positivity : 0 ≤ Real.pi / 4)
    calc
      Real.pi / 4 * (3 * (s : ℝ) + Real.sqrt (12 * (s : ℝ) ^ 2 + 3))
          = Real.pi / 4 * (3 * (s : ℝ)) +
              Real.pi / 4 * Real.sqrt (12 * (s : ℝ) ^ 2 + 3) := by ring
      _ ≤ Real.pi / 4 * (3 * (s : ℝ)) +
            Real.pi / 4 * (2 * Real.sqrt 3 * (s : ℝ) +
              Real.sqrt 3 / (4 * (s : ℝ))) := by linarith [hmul]
      _ = Real.pi * (3 + 2 * Real.sqrt 3) / 4 * (s : ℝ) +
            Real.pi * Real.sqrt 3 / (16 * (s : ℝ)) := by ring
  exact le_trans hk0_le hk

/-! **The cosecant gap.**  With `x = θ_k`, the identity
`csc x - csc(3x) = 2 cos(2x) / sin(3x)` and `sin(3x) < 3x` reduce the gap
estimate to `4k cos(π/k)/(3π)`.  For `k ≥ 10r` this exceeds `4r`; the
companion theorem proves the alternative bound `k ≥ 3πr+1` using a
linearised cosine estimate. -/

/-- Uniform csc-gap estimate: if `10 r ≤ k`, then the first/third frequency
gap exceeds `4r`.  This contains both the `r = 1` endpoint-rigidity estimate
and the uniform antipodal-hole spectral-separation estimate. -/
theorem csc_gap_gt_four_mul (r : ℕ) (hr : 1 ≤ r) {k : ℕ} (hk : 10 * r ≤ k) :
    4 * (r : ℝ) <
      1 / Real.sin (theta k) - 1 / Real.sin (3 * theta k) := by
  let x : ℝ := theta k
  have hk_pos_nat : 0 < k := by omega
  have hk10 : 10 ≤ k := by omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hk10R : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hx0 : 0 < x := by
    dsimp [x, theta]
    positivity
  have hxle : x ≤ Real.pi / 20 := by
    dsimp [x, theta]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 20)]
    nlinarith [Real.pi_pos, hk10R]
  have hsinx_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by nlinarith [Real.pi_pos, hxle])
  have h3x_pos : 0 < 3 * x := by linarith
  have hsin3_pos : 0 < Real.sin (3 * x) :=
    Real.sin_pos_of_pos_of_lt_pi h3x_pos (by nlinarith [Real.pi_pos, hxle])
  have hsin3_lt : Real.sin (3 * x) < 3 * x := Real.sin_lt h3x_pos
  have h2x_le : 2 * x ≤ Real.pi / 10 := by linarith
  have h2x_mem : 2 * x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · nlinarith [Real.pi_pos, hx0]
    · nlinarith [Real.pi_pos, h2x_le]
  have hcos2_pos : 0 < Real.cos (2 * x) := Real.cos_pos_of_mem_Ioo h2x_mem
  have hcos10_pos : 0 < Real.cos (Real.pi / 10) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have hcos_ge : Real.cos (Real.pi / 10) ≤ Real.cos (2 * x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
      (by nlinarith [Real.pi_pos]) h2x_le
  have hkcos :
      (10 : ℝ) * (r : ℝ) * Real.cos (Real.pi / 10) ≤
        (k : ℝ) * Real.cos (2 * x) := by
    have hk10rR : (10 : ℝ) * (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact mul_le_mul hk10rR hcos_ge hcos10_pos.le (by positivity)
  have hcos2_eq : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
    have h1 := Real.cos_two_mul x
    have h2 := Real.sin_sq_add_cos_sq x
    nlinarith
  have hdiff_sin :
      Real.sin (3 * x) - Real.sin x = 2 * Real.cos (2 * x) * Real.sin x := by
    rw [Real.sin_three_mul, hcos2_eq]
    ring
  have hgap_id :
      1 / Real.sin x - 1 / Real.sin (3 * x) =
        2 * Real.cos (2 * x) / Real.sin (3 * x) := by
    calc
      1 / Real.sin x - 1 / Real.sin (3 * x)
          = (Real.sin (3 * x) - Real.sin x) /
              (Real.sin x * Real.sin (3 * x)) := by
            field_simp [hsinx_pos.ne', hsin3_pos.ne']
      _ = (2 * Real.cos (2 * x) * Real.sin x) /
              (Real.sin x * Real.sin (3 * x)) := by rw [hdiff_sin]
      _ = 2 * Real.cos (2 * x) / Real.sin (3 * x) := by
            field_simp [hsinx_pos.ne', hsin3_pos.ne']
  have hstrict :
      2 * Real.cos (2 * x) / (3 * x) <
        2 * Real.cos (2 * x) / Real.sin (3 * x) :=
    div_lt_div_of_pos_left (by positivity : 0 < 2 * Real.cos (2 * x))
      hsin3_pos hsin3_lt
  have hcos_div_eq :
      2 * Real.cos (2 * x) / (3 * x) =
        4 * (k : ℝ) * Real.cos (2 * x) / (3 * Real.pi) := by
    dsimp [x, theta]
    field_simp [hkR.ne', Real.pi_pos.ne']
    ring
  have hcos_lower := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 10)
  have hlin :
      (3 : ℝ) * Real.pi <
        10 * (1 - (Real.pi / 10) ^ 2 / 2) := by
    have hpi_sq : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by
      exact sq_lt_sq.mpr (by
        rw [abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3.15)]
        exact Real.pi_lt_d2)
    norm_num at hpi_sq
    nlinarith [Real.pi_pos, hpi_sq]
  have h10cos : (3 : ℝ) * Real.pi < 10 * Real.cos (Real.pi / 10) := by
    nlinarith [hlin, hcos_lower]
  have hnum : (4 : ℝ) <
      40 * Real.cos (Real.pi / 10) / (3 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity : 0 < 3 * Real.pi)]
    nlinarith [h10cos]
  have hnumr :
      4 * (r : ℝ) <
        40 * (r : ℝ) * Real.cos (Real.pi / 10) / (3 * Real.pi) := by
    have hmul := mul_lt_mul_of_pos_left hnum (by positivity : 0 < (r : ℝ))
    calc
      4 * (r : ℝ) = (r : ℝ) * 4 := by ring
      _ < (r : ℝ) * (40 * Real.cos (Real.pi / 10) / (3 * Real.pi)) := hmul
      _ = 40 * (r : ℝ) * Real.cos (Real.pi / 10) / (3 * Real.pi) := by ring
  have hlower :
      40 * (r : ℝ) * Real.cos (Real.pi / 10) / (3 * Real.pi) ≤
        4 * (k : ℝ) * Real.cos (2 * x) / (3 * Real.pi) := by
    have hmul := mul_le_mul_of_nonneg_left hkcos
      (by positivity : 0 ≤ (4 : ℝ) / (3 * Real.pi))
    calc
      40 * (r : ℝ) * Real.cos (Real.pi / 10) / (3 * Real.pi)
          = ((4 : ℝ) / (3 * Real.pi)) *
              ((10 : ℝ) * (r : ℝ) * Real.cos (Real.pi / 10)) := by ring
      _ ≤ ((4 : ℝ) / (3 * Real.pi)) * ((k : ℝ) * Real.cos (2 * x)) := hmul
      _ = 4 * (k : ℝ) * Real.cos (2 * x) / (3 * Real.pi) := by ring
  have hcalc :
      4 * (r : ℝ) <
        1 / Real.sin x - 1 / Real.sin (3 * x) := by
    calc
      4 * (r : ℝ)
          < 40 * (r : ℝ) * Real.cos (Real.pi / 10) / (3 * Real.pi) := hnumr
      _ ≤ 4 * (k : ℝ) * Real.cos (2 * x) / (3 * Real.pi) := hlower
      _ = 2 * Real.cos (2 * x) / (3 * x) := hcos_div_eq.symm
      _ < 2 * Real.cos (2 * x) / Real.sin (3 * x) := hstrict
      _ = 1 / Real.sin x - 1 / Real.sin (3 * x) := hgap_id.symm
  simpa [x] using hcalc

/-- The second sufficient bound for antipodal holes: if
`3π r + 1 ≤ k`, then the first/third frequency csc-gap exceeds `4r`. -/
theorem csc_gap_gt_four_mul_of_three_pi (r : ℕ) (hr : 1 ≤ r) {k : ℕ}
    (hk : 3 * Real.pi * (r : ℝ) + 1 ≤ (k : ℝ)) :
    4 * (r : ℝ) <
      1 / Real.sin (theta k) - 1 / Real.sin (3 * theta k) := by
  let x : ℝ := theta k
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hk_gt10 : (10 : ℝ) < (k : ℝ) := by
    nlinarith [hk, hrR, Real.pi_gt_three]
  have hk_gt10_nat : 10 < k := by exact_mod_cast hk_gt10
  have hk_pos_nat : 0 < k := by omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hx0 : 0 < x := by
    dsimp [x, theta]
    positivity
  have hxle : x ≤ Real.pi / 20 := by
    dsimp [x, theta]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 20)]
    have hk10R : (10 : ℝ) ≤ (k : ℝ) := by linarith
    nlinarith [Real.pi_pos, hk10R]
  have hsinx_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by nlinarith [Real.pi_pos, hxle])
  have h3x_pos : 0 < 3 * x := by linarith
  have hsin3_pos : 0 < Real.sin (3 * x) :=
    Real.sin_pos_of_pos_of_lt_pi h3x_pos (by nlinarith [Real.pi_pos, hxle])
  have hsin3_lt : Real.sin (3 * x) < 3 * x := Real.sin_lt h3x_pos
  have h2x_le : 2 * x ≤ Real.pi / 10 := by linarith
  have h2x_mem : 2 * x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · nlinarith [Real.pi_pos, hx0]
    · nlinarith [Real.pi_pos, h2x_le]
  have hcos2_pos : 0 < Real.cos (2 * x) := Real.cos_pos_of_mem_Ioo h2x_mem
  have hcos2_eq : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
    have h1 := Real.cos_two_mul x
    have h2 := Real.sin_sq_add_cos_sq x
    nlinarith
  have hdiff_sin :
      Real.sin (3 * x) - Real.sin x = 2 * Real.cos (2 * x) * Real.sin x := by
    rw [Real.sin_three_mul, hcos2_eq]
    ring
  have hgap_id :
      1 / Real.sin x - 1 / Real.sin (3 * x) =
        2 * Real.cos (2 * x) / Real.sin (3 * x) := by
    calc
      1 / Real.sin x - 1 / Real.sin (3 * x)
          = (Real.sin (3 * x) - Real.sin x) /
              (Real.sin x * Real.sin (3 * x)) := by
            field_simp [hsinx_pos.ne', hsin3_pos.ne']
      _ = (2 * Real.cos (2 * x) * Real.sin x) /
              (Real.sin x * Real.sin (3 * x)) := by rw [hdiff_sin]
      _ = 2 * Real.cos (2 * x) / Real.sin (3 * x) := by
            field_simp [hsinx_pos.ne', hsin3_pos.ne']
  have hstrict :
      2 * Real.cos (2 * x) / (3 * x) <
        2 * Real.cos (2 * x) / Real.sin (3 * x) :=
    div_lt_div_of_pos_left (by positivity : 0 < 2 * Real.cos (2 * x))
      hsin3_pos hsin3_lt
  have hcos_div_eq :
      2 * Real.cos (2 * x) / (3 * x) =
        4 * (k : ℝ) * Real.cos (2 * x) / (3 * Real.pi) := by
    dsimp [x, theta]
    field_simp [hkR.ne', Real.pi_pos.ne']
    ring
  have hpi_sq : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by
    exact sq_lt_sq.mpr (by
      rw [abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3.15)]
      exact Real.pi_lt_d2)
  norm_num at hpi_sq
  have hpi_le_2k : Real.pi ^ 2 ≤ 2 * (k : ℝ) := by
    nlinarith [hpi_sq, hk_gt10]
  have htwox : 2 * x = Real.pi / (k : ℝ) := by
    dsimp [x, theta]
    field_simp [hkR.ne', Real.pi_pos.ne']
  have hcos_base := Real.one_sub_sq_div_two_le_cos (x := 2 * x)
  have hineq : (2 * x) ^ 2 / 2 ≤ 1 / (k : ℝ) := by
    rw [htwox]
    have hsq : (Real.pi / (k : ℝ)) ^ 2 / 2 =
        Real.pi ^ 2 / (2 * (k : ℝ) ^ 2) := by
      field_simp [hkR.ne']
    rw [hsq, div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ) ^ 2)]
    have hrhs : (1 / (k : ℝ)) * (2 * (k : ℝ) ^ 2) = 2 * (k : ℝ) := by
      field_simp [hkR.ne']
    rw [hrhs]
    exact hpi_le_2k
  have hcos_k : 1 - 1 / (k : ℝ) ≤ Real.cos (2 * x) := by
    linarith
  have hlower1 :
      4 * (k : ℝ) * (1 - 1 / (k : ℝ)) / (3 * Real.pi) ≤
        4 * (k : ℝ) * Real.cos (2 * x) / (3 * Real.pi) := by
    have hm := mul_le_mul_of_nonneg_left hcos_k
      (by positivity : 0 ≤ (4 : ℝ) * (k : ℝ) / (3 * Real.pi))
    calc
      4 * (k : ℝ) * (1 - 1 / (k : ℝ)) / (3 * Real.pi)
          = ((4 : ℝ) * (k : ℝ) / (3 * Real.pi)) * (1 - 1 / (k : ℝ)) := by
            ring
      _ ≤ ((4 : ℝ) * (k : ℝ) / (3 * Real.pi)) * Real.cos (2 * x) := hm
      _ = 4 * (k : ℝ) * Real.cos (2 * x) / (3 * Real.pi) := by ring
  have hfrac_eq :
      4 * (k : ℝ) * (1 - 1 / (k : ℝ)) / (3 * Real.pi) =
        4 * ((k : ℝ) - 1) / (3 * Real.pi) := by
    field_simp [hkR.ne']
  have hkminus : 3 * Real.pi * (r : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hrbound :
      4 * (r : ℝ) ≤ 4 * ((k : ℝ) - 1) / (3 * Real.pi) := by
    have hmul := mul_le_mul_of_nonneg_left hkminus
      (by positivity : 0 ≤ (4 : ℝ) / (3 * Real.pi))
    calc
      4 * (r : ℝ) = ((4 : ℝ) / (3 * Real.pi)) *
          (3 * Real.pi * (r : ℝ)) := by
            field_simp [Real.pi_pos.ne']
      _ ≤ ((4 : ℝ) / (3 * Real.pi)) * ((k : ℝ) - 1) := hmul
      _ = 4 * ((k : ℝ) - 1) / (3 * Real.pi) := by ring
  have hlow :
      4 * (r : ℝ) ≤
        4 * (k : ℝ) * Real.cos (2 * x) / (3 * Real.pi) := by
    calc
      4 * (r : ℝ) ≤ 4 * ((k : ℝ) - 1) / (3 * Real.pi) := hrbound
      _ = 4 * (k : ℝ) * (1 - 1 / (k : ℝ)) / (3 * Real.pi) :=
            hfrac_eq.symm
      _ ≤ 4 * (k : ℝ) * Real.cos (2 * x) / (3 * Real.pi) := hlower1
  have hcalc :
      4 * (r : ℝ) <
        1 / Real.sin x - 1 / Real.sin (3 * x) := by
    calc
      4 * (r : ℝ)
          ≤ 4 * (k : ℝ) * Real.cos (2 * x) / (3 * Real.pi) := hlow
      _ = 2 * Real.cos (2 * x) / (3 * x) := hcos_div_eq.symm
      _ < 2 * Real.cos (2 * x) / Real.sin (3 * x) := hstrict
      _ = 1 / Real.sin x - 1 / Real.sin (3 * x) := hgap_id.symm
  simpa [x] using hcalc

/-! ### Root-of-unity and circular-frequency helpers -/

/-- A primitive `2k`-th root of unity `ζ_k = exp(iπ/k)`. -/
def zeta (k : ℕ) : ℂ :=
  Complex.exp (Complex.I * (Real.pi : ℂ) / (k : ℂ))

/-- The shorter circular frequency distance `min(t, 2k - t)`. -/
def freqDist (k t : ℕ) : ℕ := min t (2 * k - t)

/-- Power of `ζ_k` written as a complex exponential. -/
lemma zeta_pow_eq_exp (k t : ℕ) (hk : 0 < k) :
    zeta k ^ t =
      Complex.exp (Complex.I * (((t : ℝ) * Real.pi / (k : ℝ) : ℝ) : ℂ)) := by
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  dsimp [zeta]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp [hkc]

/-- `ζ_k ^ k = -1`. -/
lemma zeta_pow_k (k : ℕ) (hk : 1 ≤ k) : zeta k ^ k = -1 := by
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  dsimp [zeta]
  rw [← Complex.exp_nat_mul]
  have harg : (k : ℂ) * (Complex.I * (Real.pi : ℂ) / (k : ℂ)) =
      (Real.pi : ℂ) * Complex.I := by
    field_simp [hkc]
  rw [harg, Complex.exp_pi_mul_I]

/-- For `0 < t < 2k`, `ζ_k ^ t ≠ 1`. -/
lemma zeta_pow_ne_one {k t : ℕ} (hk : 0 < k) (ht0 : 0 < t) (ht2 : t < 2 * k) :
    zeta k ^ t ≠ 1 := by
  intro h
  let x : ℝ := (t : ℝ) * Real.pi / (k : ℝ)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [zeta_pow_eq_exp k t hk] at h
  change Complex.exp (Complex.I * (x : ℂ)) = 1 at h
  have hsub : Complex.exp (Complex.I * (x : ℂ)) - 1 = 0 := by rw [h]; ring
  have hnorm := Complex.norm_exp_I_mul_ofReal_sub_one x
  rw [hsub, norm_zero] at hnorm
  have hreal : (2 : ℝ) * Real.sin (x / 2) = 0 := norm_eq_zero.mp hnorm.symm
  have hsin0 : Real.sin (x / 2) = 0 :=
    (mul_eq_zero.mp hreal).resolve_left (by norm_num)
  have hx2_pos : 0 < x / 2 := by dsimp [x]; positivity
  have hx2_lt : x / 2 < Real.pi := by
    have ht2R : (t : ℝ) < 2 * (k : ℝ) := by exact_mod_cast ht2
    dsimp [x]
    have hden : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hrew : (t : ℝ) * Real.pi / (k : ℝ) / 2 =
        (t : ℝ) * Real.pi / (2 * (k : ℝ)) := by field_simp [hkR.ne']
    rw [hrew, div_lt_iff₀ hden]
    nlinarith [Real.pi_pos, ht2R]
  have hsinpos : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hx2_pos hx2_lt
  linarith

/-- The `k`-th power of `ζ_k ^ t` is `(-1)^t`. -/
lemma pow_k_eq_neg_one_pow (k t : ℕ) (hk : 1 ≤ k) :
    (zeta k ^ t) ^ k = (-1) ^ t := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, zeta_pow_k k hk]

/-- Geometric sum `∑_{a=0}^{k-1} ζ_k^{ta} = (1-(-1)^t)/(1-ζ_k^t)`. -/
lemma sum_range_zeta_pow {k t : ℕ} (hk : 0 < k) (ht0 : 0 < t) (ht2 : t < 2 * k) :
    ∑ a ∈ Finset.range k, (zeta k) ^ (t * a) =
      (1 - (-1) ^ t) / (1 - zeta k ^ t) := by
  have hqne : zeta k ^ t ≠ 1 := zeta_pow_ne_one hk ht0 ht2
  have hgeom := geom_sum_eq hqne k
  have hqk := pow_k_eq_neg_one_pow k t (by omega)
  have hsum1 : ∑ a ∈ Finset.range k, (zeta k) ^ (t * a) =
      ∑ a ∈ Finset.range k, (zeta k ^ t) ^ a := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [pow_mul]
  rw [hsum1, hgeom, hqk]
  have h1 : zeta k ^ t - 1 ≠ 0 := sub_ne_zero.mpr hqne
  have h2 : 1 - zeta k ^ t ≠ 0 := by
    intro hzero
    apply hqne
    linear_combination -hzero
  field_simp [h1, h2]
  ring

/-- Exact modulus formula `|1-ζ_k^t| = 2|sin(πt/(2k))|`. -/
lemma norm_one_sub_zeta_pow (k t : ℕ) (hk : 0 < k) :
    ‖1 - zeta k ^ t‖ =
      2 * |Real.sin ((t : ℝ) * Real.pi / (2 * (k : ℝ)))| := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [zeta_pow_eq_exp k t hk]
  have hnorm := Complex.norm_exp_I_mul_ofReal_sub_one ((t : ℝ) * Real.pi / (k : ℝ))
  have hrew : ((t : ℝ) * Real.pi / (k : ℝ)) / 2 =
      (t : ℝ) * Real.pi / (2 * (k : ℝ)) := by field_simp [hkR.ne']
  rw [show (1 : ℂ) - Complex.exp (Complex.I * (((t : ℝ) * Real.pi / (k : ℝ) : ℝ) : ℂ)) =
      -(Complex.exp (Complex.I * (((t : ℝ) * Real.pi / (k : ℝ) : ℝ) : ℂ)) - 1) by ring]
  rw [norm_neg, hnorm, hrew, Real.norm_eq_abs, abs_mul]
  norm_num

/-- Sine monotonicity bound for angles of circular frequency at most `k`. -/
lemma angle_le_pi_div_two {m k : ℕ} (hmk : m ≤ k) (hk : 0 < k) :
    (m : ℝ) * Real.pi / (2 * (k : ℝ)) ≤ Real.pi / 2 := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hmkR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
  have hmfrac : (m : ℝ) / (2 * (k : ℝ)) ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ))]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hmfrac Real.pi_pos.le
  have h1 : Real.pi * ((m : ℝ) / (2 * (k : ℝ))) =
      (m : ℝ) * Real.pi / (2 * (k : ℝ)) := by ring
  have h2 : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  rwa [h1, h2] at hmul

/-- Folding a frequency to `freqDist k t` preserves its `|sin|`. -/
lemma abs_sin_eq_freqDist {k t : ℕ} (hk : 0 < k) (ht0 : 0 < t) (ht2 : t < 2 * k) :
    |Real.sin ((t : ℝ) * Real.pi / (2 * (k : ℝ)))| =
      Real.sin ((freqDist k t : ℝ) * Real.pi / (2 * (k : ℝ))) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_cases hle : t ≤ k
  · have hmin : freqDist k t = t := by
      dsimp [freqDist]; apply min_eq_left; omega
    rw [hmin]
    have h0 : 0 ≤ (t : ℝ) * Real.pi / (2 * (k : ℝ)) := by positivity
    have hlepi : (t : ℝ) * Real.pi / (2 * (k : ℝ)) ≤ Real.pi := by
      have h1 := angle_le_pi_div_two hle hk
      linarith [Real.pi_pos]
    have hnonneg := Real.sin_nonneg_of_nonneg_of_le_pi h0 hlepi
    rw [abs_of_nonneg hnonneg]
  · have ht_gt : k < t := by omega
    have hm_def : freqDist k t = 2 * k - t := by
      dsimp [freqDist]; apply min_eq_right; omega
    rw [hm_def]
    let m := 2 * k - t
    have hmpos : 0 < m := by omega
    have hm_lt_k : m < k := by omega
    have htheta_eq :
        (t : ℝ) * Real.pi / (2 * (k : ℝ)) =
          Real.pi - (m : ℝ) * Real.pi / (2 * (k : ℝ)) := by
      have ht_eq : t + m = 2 * k := by dsimp [m]; omega
      have hcast : (t : ℝ) + (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast ht_eq
      field_simp [hkR.ne']
      nlinarith [Real.pi_pos, hcast]
    rw [htheta_eq, Real.sin_pi_sub]
    have h0 : 0 ≤ (m : ℝ) * Real.pi / (2 * (k : ℝ)) := by positivity
    have hlepi : (m : ℝ) * Real.pi / (2 * (k : ℝ)) ≤ Real.pi := by
      have h1 := angle_le_pi_div_two (le_of_lt hm_lt_k) hk
      linarith [Real.pi_pos]
    have hnonneg := Real.sin_nonneg_of_nonneg_of_le_pi h0 hlepi
    rw [abs_of_nonneg hnonneg]


end

end PuncturedIntervalSumsets


/-!
# Chapter 10. The full non-antipodal punctured-interval theorem

*Source module: `PuncturedIntervalNonAntipodal.lean`.*

Let `s ≥ 1`, `J = {0,...,k+s-1} ⊆ Z/2kZ`, and `R ⊆ {1,...,k+s-2}` with
`|R| = s`; put `A = J \ R`.  For odd frequencies the interval has modulus

  |S_J(ξ)| = |cos(π ξ s/(2k))| / |sin(π ξ/(2k))|,

and deleting `s` holes changes the modulus by at most `s`.  The first
frequency therefore dominates every unit frequency `v ≠ ±1` under the scalar
criterion, in particular for `k ≥ k0(s)`.  The exceptional branches are:
`v = -1` misses only `0`, and `v = +1` has a reflection stabilizer exactly
when `R` is palindromic with axis `k+s-1`.  The chapter culminates in
`m6_isSumsetProperty_iff_of_k0`: for `k ≥ k0(s)`, `A = J \ R` has the sumset
property if and only if `R` is not palindromic.
-/


/-!
# m6: non-antipodal punctured-interval Fourier bounds

This file formalises the Fourier bounds for `A = J \ R` with
`J = {0,...,k+s-1} ⊆ ZMod (2k)`, `R ⊆ {1,...,k+s-2}`, `|R| = s`,
and derives the scalar punctured criterion `puncturedCriterion s k` and hence
the closed-form threshold from `Block4TrigInequalities`.
-/

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

open Finset Complex
open scoped BigOperators

namespace PuncturedIntervalSumsets

/-- The interval `J = {0,1,...,m-1}` cast into `ZMod (2k)`. -/
def m6_interval (k m : ℕ) : Finset (ZMod (2 * k)) :=
  (Finset.range m).image fun j : ℕ => (j : ZMod (2 * k))

/-- The punctured set `J \ R` in `ZMod (2k)`. -/
def m6_punctured (k s : ℕ) (R : Finset ℕ) : Finset (ZMod (2 * k)) :=
  m6_interval k (k + s) \
    (R.image fun r : ℕ => (r : ZMod (2 * k)))

section Helpers

variable {k : ℕ} [NeZero (2 * k)]

lemma m6_pos_k : 0 < k := by
  have := NeZero.pos (2 * k); omega

/-- The standard additive character of `ZMod (2k)` at a natural multiple is
`zeta k` to the corresponding power. -/
lemma m6_stdAddChar_natCast_mul (k j t : ℕ) [NeZero (2 * k)] (hk : 0 < k) :
    ZMod.stdAddChar (((j * t : ℕ) : ZMod (2 * k))) = (zeta k) ^ (j * t) := by
  rw [zeta_pow_eq_exp k (j * t) hk]
  have hcast : ((j * t : ℕ) : ZMod (2 * k)) = (((j * t : ℕ) : ℤ) : ZMod (2 * k)) := by
    norm_cast
  rw [hcast, ZMod.stdAddChar_coe (N := 2 * k) (j := (j * t : ℕ))]
  congr 1
  have hkR : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  push_cast
  field_simp [hkR]

lemma m6_card_interval {m : ℕ} (hm : m ≤ 2 * k) :
    (m6_interval k m).card = m := by
  classical
  rw [m6_interval, card_image_of_injOn]
  · exact card_range m
  · intro a ha b hb hab
    have ha' : a < m := mem_range.mp ha
    have hb' : b < m := mem_range.mp hb
    have h := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt (by omega : a < 2 * k),
      ZMod.val_natCast_of_lt (by omega : b < 2 * k)] at h
    exact h

lemma m6_sum_interval {m t : ℕ} (hm : m ≤ 2 * k) :
    fourierSum (m6_interval k m) ((t : ℕ) : ZMod (2 * k)) =
      ∑ j ∈ Finset.range m, (zeta k) ^ (j * t) := by
  classical
  rw [fourierSum, m6_interval, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j hj
    have hprod : ((j : ℕ) : ZMod (2 * k)) * ((t : ℕ) : ZMod (2 * k)) =
        ((j * t : ℕ) : ZMod (2 * k)) := by push_cast; ring
    rw [hprod]
    exact m6_stdAddChar_natCast_mul k j t (m6_pos_k (k := k))
  · intro a ha b hb hab
    have ha' : a < m := mem_range.mp ha
    have hb' : b < m := mem_range.mp hb
    have h := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt (by omega : a < 2 * k),
      ZMod.val_natCast_of_lt (by omega : b < 2 * k)] at h
    exact h

/-- Exact modulus of `1 + exp (I x)`. -/
lemma m6_norm_one_add_exp_I_mul (x : ℝ) :
    ‖(1 : ℂ) + Complex.exp (Complex.I * (x : ℂ))‖ =
      |2 * Real.cos (x / 2)| := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (x + Real.pi)
  have hexp : Complex.exp (Complex.I * ((x + Real.pi : ℝ) : ℂ)) =
      -(Complex.exp (Complex.I * (x : ℂ))) := by
    have hadd : Complex.I * ((x + Real.pi : ℝ) : ℂ) =
        Complex.I * (x : ℂ) + (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hadd, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hsub : Complex.exp (Complex.I * ((x + Real.pi : ℝ) : ℂ)) - 1 =
      -((1 : ℂ) + Complex.exp (Complex.I * (x : ℂ))) := by
    rw [hexp]; ring
  have hsin : (x + Real.pi) / 2 = x / 2 + Real.pi / 2 := by ring
  rw [hsub, norm_neg, hsin, Real.sin_add_pi_div_two, Real.norm_eq_abs] at h
  exact h

/-- The angle `t π/(2k)` lies in `(0, π)` for `0 < t < 2k`. -/
lemma m6_angle_sin_pos {t : ℕ} (ht0 : 0 < t) (ht2 : t < 2 * k) :
    0 < Real.sin ((t : ℝ) * theta k) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · dsimp [theta]
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (m6_pos_k (k := k))
    positivity
  · dsimp [theta]
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (m6_pos_k (k := k))
    have ht2R : (t : ℝ) < 2 * (k : ℝ) := by exact_mod_cast ht2
    have hrew : (t : ℝ) * (Real.pi / (2 * (k : ℝ))) =
        (t : ℝ) * Real.pi / (2 * (k : ℝ)) := by ring
    rw [hrew, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
    nlinarith [Real.pi_pos, ht2R]

/-- Geometric sum for the odd frequency `t` on an interval of length `k+s`. -/
lemma m6_sum_zeta_odd {s t : ℕ} (hk : 0 < k) (ht0 : 0 < t) (ht2 : t < 2 * k)
    (htodd : Odd t) :
    ∑ j ∈ Finset.range (k + s), (zeta k) ^ (j * t) =
      (1 + (zeta k) ^ (t * s)) / (1 - zeta k ^ t) := by
  let q := zeta k ^ t
  have hqne : q ≠ 1 := zeta_pow_ne_one hk ht0 ht2
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hqne
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hqne)
  have hqk : q ^ k = (-1) ^ t := pow_k_eq_neg_one_pow k t (by omega)
  have hqks : q ^ (k + s) = -(zeta k) ^ (t * s) := by
    rw [pow_add, hqk, htodd.neg_one_pow]
    have hqs : q ^ s = (zeta k) ^ (t * s) := by
      dsimp [q]
      rw [pow_mul]
    rw [hqs]
    ring
  have hsum_pow : ∑ j ∈ Finset.range (k + s), q ^ j =
      (q ^ (k + s) - 1) / (q - 1) := by
    simpa using geom_sum_eq hqne (k + s)
  calc
    ∑ j ∈ Finset.range (k + s), (zeta k) ^ (j * t) =
        ∑ j ∈ Finset.range (k + s), q ^ j := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp [q]
      rw [mul_comm j t, pow_mul]
    _ = (q ^ (k + s) - 1) / (q - 1) := hsum_pow
    _ = (1 + (zeta k) ^ (t * s)) / (1 - zeta k ^ t) := by
      rw [hqks]
      have hnum : -(zeta k) ^ (t * s) - 1 =
          -(1 + (zeta k) ^ (t * s)) := by ring
      have hden : q - 1 = -(1 - zeta k ^ t) := by
        dsimp [q]; ring
      rw [hnum, hden, neg_div_neg_eq]

/-! **Exact odd-frequency modulus of the interval `J`.**  Summing the
geometric progression at an odd frequency `t` gives
`S_J(t) = 2/(1 - ζ^t)`, whose modulus is
`|cos(t s θ_k)| / |sin(t θ_k)|` with `θ_k = π/(2k)`.  The elementary
identity `‖1 + e^{ix}‖ = 2|cos(x/2)|` is the only complex-analytic input. -/

/-- Exact modulus formula for the interval Fourier sum at odd frequency `t`. -/
lemma m6_norm_fourierSum_interval_odd {s t : ℕ} (hm : k + s ≤ 2 * k)
    (ht0 : 0 < t) (ht2 : t < 2 * k) (htodd : Odd t) :
    ‖fourierSum (m6_interval k (k + s)) ((t : ℕ) : ZMod (2 * k))‖ =
      |Real.cos (((t : ℝ) * (s : ℝ)) * theta k)| /
        |Real.sin ((t : ℝ) * theta k)| := by
  have hk := m6_pos_k (k := k)
  rw [m6_sum_interval (t := t) hm, m6_sum_zeta_odd hk ht0 ht2 htodd]
  rw [norm_div]
  let A : ℝ := ((t : ℝ) * (s : ℝ)) * theta k
  have hnum : ‖(1 : ℂ) + (zeta k) ^ (t * s)‖ = 2 * |Real.cos A| := by
    rw [zeta_pow_eq_exp k (t * s) hk]
    have hx : ((t * s : ℕ) : ℝ) * Real.pi / (k : ℝ) = 2 * A := by
      dsimp [A, theta]
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      push_cast
      field_simp [hkR]
    have hexp : Complex.exp (Complex.I *
        ((((t * s : ℕ) : ℝ) * Real.pi / (k : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * A : ℝ) : ℂ)) := by
      rw [hx]
    rw [hexp, m6_norm_one_add_exp_I_mul (2 * A)]
    have hhalf : (2 * A) / 2 = A := by ring
    rw [hhalf, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hden : ‖(1 : ℂ) - (zeta k) ^ t‖ =
      2 * |Real.sin ((t : ℝ) * theta k)| := by
    have h := norm_one_sub_zeta_pow k t hk
    have heq : (t : ℝ) * Real.pi / (2 * (k : ℝ)) = (t : ℝ) * theta k := by
      dsimp [theta]; ring
    rw [heq] at h
    exact h
  rw [hnum, hden]
  have hsinpos := m6_angle_sin_pos (k := k) (t := t) ht0 ht2
  rw [abs_of_pos hsinpos]
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

lemma m6_circularDist_le_k (x : ZMod (2 * k)) : circularDist x ≤ k := by
  dsimp [circularDist]
  rw [ZMod.valMinAbs_natAbs_eq_min]
  have hx := ZMod.val_lt x
  by_cases h : x.val ≤ k
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by omega)

/-- The circular distance of a unit in `ZMod (2k)` is odd. -/
lemma m6_odd_circularDist_unit (v : (ZMod (2 * k))ˣ) :
    Odd (circularDist (v : ZMod (2 * k))) := by
  let d := (v : ZMod (2 * k)).val
  have hdlt : d < 2 * k := ZMod.val_lt (v : ZMod (2 * k))
  have hdval : (d : ZMod (2 * k)) = (v : ZMod (2 * k)) := by
    dsimp [d]
    exact ZMod.natCast_zmod_val (v : ZMod (2 * k))
  have hunit : IsUnit (d : ZMod (2 * k)) := by
    rw [hdval]
    exact v.isUnit
  have hcop : Nat.Coprime d (2 * k) := (ZMod.isUnit_iff_coprime d (2 * k)).mp hunit
  have hdodd : Odd d := by
    rw [← Nat.not_even_iff_odd]
    intro heven
    have h2d : 2 ∣ d := even_iff_two_dvd.mp heven
    have h2K : 2 ∣ 2 * k := ⟨k, by ring⟩
    have hg : Nat.gcd d (2 * k) = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    have h2g : 2 ∣ Nat.gcd d (2 * k) := Nat.dvd_gcd h2d h2K
    rw [hg] at h2g
    omega
  have hmin : circularDist (v : ZMod (2 * k)) = min d (2 * k - d) := by
    dsimp [circularDist, d]
    rw [ZMod.valMinAbs_natAbs_eq_min]
  rw [hmin]
  by_cases hdk : d ≤ k
  · have hmeq : min d (2 * k - d) = d := min_eq_left (by omega)
    rw [hmeq]
    exact hdodd
  · have hmeq : min d (2 * k - d) = 2 * k - d := min_eq_right (by omega)
    rw [hmeq]
    rcases hdodd with ⟨a, ha⟩
    refine ⟨k - a - 1, ?_⟩
    omega

lemma m6_unit_circularDist_ne_one {v : (ZMod (2 * k))ˣ} (hv1 : v ≠ 1) (hvm1 : v ≠ -1) :
    circularDist (v : ZMod (2 * k)) ≠ 1 := by
  intro h
  have hk1 : 1 ≤ k := m6_pos_k (k := k)
  rcases (circularDist_eq_natCast_iff (k := k) (e := 1) hk1 (v : ZMod (2 * k))).mp h with hv | hv
  · apply hv1
    apply Units.ext
    simpa using hv
  · apply hvm1
    apply Units.ext
    simpa using hv

lemma m6_unit_circularDist_ge_three {v : (ZMod (2 * k))ˣ} (hv1 : v ≠ 1) (hvm1 : v ≠ -1) :
    3 ≤ circularDist (v : ZMod (2 * k)) := by
  have hodd := m6_odd_circularDist_unit (k := k) v
  have hne := m6_unit_circularDist_ne_one (k := k) hv1 hvm1
  rcases hodd with ⟨a, ha⟩
  have ha0 : a ≠ 0 := by
    intro h0
    apply hne
    rw [ha, h0]
    norm_num
  omega

/-! **Bound for unit frequencies `v ≠ ±1`.**  A unit `v` has odd circular
distance `‖v‖ ∈ [3, k-1]`, so `|sin(v θ)| ≥ sin(3 θ_k)` and the interval
modulus is at most `csc(3 θ_k)`. -/

/-- Uniform interval Fourier bound at any unit frequency `v ∉ {±1}`. -/
lemma m6_norm_fourierSum_interval_v_le {s : ℕ} (hm : k + s ≤ 2 * k)
    (v : (ZMod (2 * k))ˣ) (hv1 : v ≠ 1) (hvm1 : v ≠ -1) :
    ‖fourierSum (m6_interval k (k + s)) (v : ZMod (2 * k))‖ ≤
      1 / Real.sin (3 * theta k) := by
  let e := circularDist (v : ZMod (2 * k))
  have hodd : Odd e := m6_odd_circularDist_unit (k := k) v
  have he3 : 3 ≤ e := m6_unit_circularDist_ge_three (k := k) hv1 hvm1
  have hek : e ≤ k := m6_circularDist_le_k (k := k) (v : ZMod (2 * k))
  have he2k : e < 2 * k := by omega
  have hsign : (v : ZMod (2 * k)) = (e : ZMod (2 * k)) ∨
      (v : ZMod (2 * k)) = -(e : ZMod (2 * k)) :=
    (circularDist_eq_natCast_iff (k := k) hek (v : ZMod (2 * k))).mp rfl
  have hnorm : ‖fourierSum (m6_interval k (k + s)) (v : ZMod (2 * k))‖ =
      ‖fourierSum (m6_interval k (k + s)) ((e : ℕ) : ZMod (2 * k))‖ := by
    rcases hsign with hv | hv
    · rw [hv]
    · rw [hv, repair_fourierSum_neg]
      exact Complex.norm_conj _
  rw [hnorm, m6_norm_fourierSum_interval_odd (k := k) (s := s) (t := e) hm
    (by omega) he2k hodd]
  let A : ℝ := ((e : ℝ) * (s : ℝ)) * theta k
  have hnum : |Real.cos A| ≤ 1 := Real.abs_cos_le_one A
  have hsinpos : 0 < Real.sin ((e : ℝ) * theta k) :=
    m6_angle_sin_pos (k := k) (t := e) (by omega) he2k
  have hsin3pos : 0 < Real.sin (3 * theta k) := by
    have hk3 : 3 ≤ k := by omega
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast m6_pos_k (k := k)
    apply Real.sin_pos_of_pos_of_lt_pi
    · dsimp [theta]; positivity
    · dsimp [theta]
      have hrew : 3 * (Real.pi / (2 * (k : ℝ))) = 3 * Real.pi / (2 * (k : ℝ)) := by ring
      rw [hrew, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
      have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      nlinarith [Real.pi_pos, hk3R]
  have hle_sin : Real.sin (3 * theta k) ≤ Real.sin ((e : ℝ) * theta k) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have htheta_pos : 0 < theta k := by
        dsimp [theta]
        have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast m6_pos_k (k := k)
        positivity
      linarith [Real.pi_pos]
    · dsimp [theta]
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast m6_pos_k (k := k)
      have heR : (e : ℝ) ≤ (k : ℝ) := by exact_mod_cast hek
      have hrew : (e : ℝ) * (Real.pi / (2 * (k : ℝ))) =
          (e : ℝ) * Real.pi / (2 * (k : ℝ)) := by ring
      rw [hrew, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
      nlinarith [Real.pi_pos]
    · have heR : (3 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he3
      exact mul_le_mul_of_nonneg_right heR (by dsimp [theta]; positivity)
  have hrecip : 1 / Real.sin ((e : ℝ) * theta k) ≤ 1 / Real.sin (3 * theta k) :=
    (one_div_le_one_div hsinpos hsin3pos).mpr hle_sin
  rw [abs_of_pos hsinpos]
  calc
    |Real.cos A| / Real.sin ((e : ℝ) * theta k) ≤
        1 / Real.sin ((e : ℝ) * theta k) :=
      div_le_div_of_nonneg_right hnum hsinpos.le
    _ ≤ 1 / Real.sin (3 * theta k) := hrecip

lemma m6_fourierSum_sdiff {A B : Finset (ZMod (2 * k))} (hBA : B ⊆ A)
    (ξ : ZMod (2 * k)) :
    fourierSum (A \ B) ξ = fourierSum A ξ - fourierSum B ξ := by
  rw [eq_sub_iff_add_eq]
  exact Finset.sum_sdiff hBA (f := fun x : ZMod (2 * k) => ZMod.stdAddChar (x * ξ))

lemma m6_card_Rcast {s : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hm : k + s ≤ 2 * k) :
    (R.image fun r : ℕ => (r : ZMod (2 * k))).card = R.card := by
  classical
  rw [card_image_of_injOn]
  intro a ha b hb hab
  have haI1 := (mem_Icc.mp (hR ha)).1
  have haI2 := (mem_Icc.mp (hR ha)).2
  have hbI1 := (mem_Icc.mp (hR hb)).1
  have hbI2 := (mem_Icc.mp (hR hb)).2
  have h := congrArg ZMod.val hab
  rw [ZMod.val_natCast_of_lt (by omega : a < 2 * k),
    ZMod.val_natCast_of_lt (by omega : b < 2 * k)] at h
  exact h

lemma m6_Rcast_subset_interval {s : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (k + s - 2)) :
    (R.image fun r : ℕ => (r : ZMod (2 * k))) ⊆ m6_interval k (k + s) := by
  intro x hx
  rcases mem_image.mp hx with ⟨r, hr, rfl⟩
  apply mem_image.mpr
  refine ⟨r, mem_range.mpr ?_, rfl⟩
  have hrI1 := (mem_Icc.mp (hR hr)).1
  have hrI2 := (mem_Icc.mp (hR hr)).2
  omega

lemma m6_norm_fourierSum_Rcast_le {s : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hRcard : R.card = s)
    (hm : k + s ≤ 2 * k) (ξ : ZMod (2 * k)) :
    ‖fourierSum (R.image fun r : ℕ => (r : ZMod (2 * k))) ξ‖ ≤ (s : ℝ) := by
  calc
    ‖fourierSum (R.image fun r : ℕ => (r : ZMod (2 * k))) ξ‖
        ≤ ((R.image fun r : ℕ => (r : ZMod (2 * k))).card : ℝ) :=
      norm_fourierSum_le_card _ ξ
    _ = (R.card : ℝ) := by rw [m6_card_Rcast (k := k) hR hm]
    _ = (s : ℝ) := by rw [hRcard]

/-! **Deleting `s` holes changes the modulus by at most `s`.**  Write
`S_A(ξ) = S_J(ξ) - ∑_{r∈R} ζ^{ξr}`; the hole term has modulus at most
`|R| = s`, and the triangle inequality gives the two-sided estimate. -/

/-- The Fourier sum of `A = J \ R` differs from that of `J` in modulus by at
most `s`. -/
lemma m6_norm_diff_fourier_punctured_le {s : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hRcard : R.card = s)
    (hm : k + s ≤ 2 * k) (ξ : ZMod (2 * k)) :
    |‖fourierSum (m6_punctured k s R) ξ‖ -
        ‖fourierSum (m6_interval k (k + s)) ξ‖| ≤ (s : ℝ) := by
  have hsub := m6_Rcast_subset_interval (k := k) (s := s) hR
  have hA : fourierSum (m6_punctured k s R) ξ =
      fourierSum (m6_interval k (k + s)) ξ -
        fourierSum (R.image fun r : ℕ => (r : ZMod (2 * k))) ξ :=
    m6_fourierSum_sdiff hsub ξ
  rw [hA]
  have htri : |‖fourierSum (m6_interval k (k + s)) ξ -
        fourierSum (R.image fun r : ℕ => (r : ZMod (2 * k))) ξ‖ -
        ‖fourierSum (m6_interval k (k + s)) ξ‖| ≤
      ‖fourierSum (R.image fun r : ℕ => (r : ZMod (2 * k))) ξ‖ := by
    have h := abs_norm_sub_norm_le
      (fourierSum (m6_interval k (k + s)) ξ -
        fourierSum (R.image fun r : ℕ => (r : ZMod (2 * k))) ξ)
      (fourierSum (m6_interval k (k + s)) ξ)
    have heq : (fourierSum (m6_interval k (k + s)) ξ -
        fourierSum (R.image fun r : ℕ => (r : ZMod (2 * k))) ξ) -
        fourierSum (m6_interval k (k + s)) ξ =
        -(fourierSum (R.image fun r : ℕ => (r : ZMod (2 * k))) ξ) := by ring
    simpa [heq] using h
  exact htri.trans (m6_norm_fourierSum_Rcast_le (k := k) hR hRcard hm ξ)

lemma m6_sin_three_theta_pos {k : ℕ} [NeZero (2 * k)] (hk3 : 3 ≤ k) :
    0 < Real.sin (3 * theta k) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast m6_pos_k (k := k)
  apply Real.sin_pos_of_pos_of_lt_pi
  · dsimp [theta]; positivity
  · dsimp [theta]
    have hrew : 3 * (Real.pi / (2 * (k : ℝ))) = 3 * Real.pi / (2 * (k : ℝ)) := by ring
    rw [hrew, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
    have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    nlinarith [Real.pi_pos, hk3R]

/-! **Criterion implies strict separation at frequency `1`.**  The scalar
criterion gives `|S_J(1)| - csc(3θ) > 2s`, hence
`|S_A(1)| > s + csc(3θ)`, while every unit frequency `v ≠ ±1` has
`|S_A(v)| ≤ s + csc(3θ)`. -/

/-- Under the scalar punctured criterion, the punctured interval `A = J \ R`
has first-frequency norm strictly above `s + csc(3θ)`. -/
lemma m6_norm_fourierSum_one_gt_of_criterion {s : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hRcard : R.card = s)
    (hm : k + s ≤ 2 * k) (hk3 : 3 ≤ k) (hcrit : puncturedCriterion s k) :
    (s : ℝ) + 1 / Real.sin (3 * theta k) <
      ‖fourierSum (m6_punctured k s R) (1 : ZMod (2 * k))‖ := by
  have hJ1 := m6_norm_fourierSum_interval_odd (k := k) (s := s) (t := 1) hm
    (by norm_num) (by omega) (by norm_num : Odd 1)
  simp only [Nat.cast_one, one_mul] at hJ1
  have hsin1 : 0 < Real.sin (theta k) := by
    simpa using m6_angle_sin_pos (k := k) (t := 1) (by norm_num) (by omega : 1 < 2 * k)
  have hsin3 := m6_sin_three_theta_pos (k := k) hk3
  unfold puncturedCriterion at hcrit
  have hcos_div : 0 < Real.cos ((s : ℝ) * theta k) / Real.sin (theta k) := by
    have : 1 / Real.sin (3 * theta k) > 0 := (one_div_pos.mpr hsin3)
    linarith
  have hcos_pos : 0 < Real.cos ((s : ℝ) * theta k) := by
    have hmul : 0 < (Real.cos ((s : ℝ) * theta k) / Real.sin (theta k)) *
        Real.sin (theta k) := mul_pos hcos_div hsin1
    rwa [div_mul_cancel₀ _ hsin1.ne'] at hmul
  have hJ1eq : ‖fourierSum (m6_interval k (k + s)) (1 : ZMod (2 * k))‖ =
      Real.cos ((s : ℝ) * theta k) / Real.sin (theta k) := by
    rw [abs_of_pos hcos_pos, abs_of_pos hsin1] at hJ1
    simpa using hJ1
  have hA1_ge : Real.cos ((s : ℝ) * theta k) / Real.sin (theta k) - (s : ℝ) ≤
      ‖fourierSum (m6_punctured k s R) (1 : ZMod (2 * k))‖ := by
    have hd := m6_norm_diff_fourier_punctured_le (k := k) hR hRcard hm (1 : ZMod (2 * k))
    have hlow := (abs_le.mp hd).1
    rw [hJ1eq] at hlow
    linarith
  linarith

/-- Under the scalar punctured criterion, the punctured interval `A = J \ R`
has strict first-frequency separation `|S_A(1)| > |S_A(v)|` for every unit
`v ≠ ±1`. -/
theorem m6_fourier_separation_of_criterion {s : ℕ} {R : Finset ℕ}
    (hs : 1 ≤ s) (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hRcard : R.card = s)
    (hm : k + s ≤ 2 * k) (hk3 : 3 ≤ k) (hcrit : puncturedCriterion s k)
    (v : (ZMod (2 * k))ˣ) (hv1 : v ≠ 1) (hvm1 : v ≠ -1) :
    ‖fourierSum (m6_punctured k s R) (1 : ZMod (2 * k))‖ >
      ‖fourierSum (m6_punctured k s R) (v : ZMod (2 * k))‖ := by
  have hA1_gt := m6_norm_fourierSum_one_gt_of_criterion (k := k) hR hRcard hm hk3 hcrit
  have hJv := m6_norm_fourierSum_interval_v_le (k := k) (s := s) hm v hv1 hvm1
  have hAv_le : ‖fourierSum (m6_punctured k s R) (v : ZMod (2 * k))‖ ≤
      (s : ℝ) + 1 / Real.sin (3 * theta k) := by
    have hd := m6_norm_diff_fourier_punctured_le (k := k) hR hRcard hm (v : ZMod (2 * k))
    have hhigh := (abs_le.mp hd).2
    linarith
  linarith

lemma m6_card_punctured {s : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hRcard : R.card = s)
    (hm : k + s ≤ 2 * k) : (m6_punctured k s R).card = k := by
  classical
  have hsub := m6_Rcast_subset_interval (k := k) (s := s) hR
  unfold m6_punctured
  rw [card_sdiff_of_subset hsub, m6_card_interval (k := k) hm,
    m6_card_Rcast (k := k) hR hm, hRcard]
  omega

lemma m6_one_ne_zero_zmod : (1 : ZMod (2 * k)) ≠ 0 := by
  intro h
  have hk := m6_pos_k (k := k)
  have hv := congrArg ZMod.val h
  rw [show (1 : ZMod (2 * k)) = ((1 : ℕ) : ZMod (2 * k)) by norm_num,
    ZMod.val_natCast_of_lt (by omega : 1 < 2 * k), ZMod.val_zero] at hv
  omega

lemma m6_modulusDefect_pos_of_norm_separation
    (A : Finset (ZMod (2 * k))) (v : (ZMod (2 * k))ˣ)
    (hsep : ‖fourierSum A (1 : ZMod (2 * k))‖ >
      ‖fourierSum A (v : ZMod (2 * k))‖) :
    0 < modulusDefect A v := by
  classical
  unfold modulusDefect
  have hmem : (1 : ZMod (2 * k)) ∈ (Finset.univ.erase (0 : ZMod (2 * k))) := by
    rw [mem_erase]
    exact ⟨m6_one_ne_zero_zmod (k := k), mem_univ _⟩
  have hpos : 0 < (‖fourierSum A (1 : ZMod (2 * k))‖ -
      ‖fourierSum A ((v : ZMod (2 * k)) * 1)‖) ^ 2 := by
    rw [mul_one]
    exact sq_pos_of_pos (sub_pos.mpr hsep)
  apply Finset.sum_pos'
  · intro ξ hξ
    exact sq_nonneg _
  · exact ⟨(1 : ZMod (2 * k)), hmem, hpos⟩

/-- The scalar criterion implies the full sumset identity for all units `v ≠ ±1`. -/
theorem m6_sumset_eq_univ_of_criterion {s : ℕ} {R : Finset ℕ}
    (hs : 1 ≤ s) (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hRcard : R.card = s)
    (hm : k + s ≤ 2 * k) (hk3 : 3 ≤ k) (hcrit : puncturedCriterion s k)
    (v : (ZMod (2 * k))ˣ) (hv1 : v ≠ 1) (hvm1 : v ≠ -1) :
    sumset (m6_punctured k s R) (dilatedCompl (m6_punctured k s R) v) = univ := by
  have hsep := m6_fourier_separation_of_criterion (k := k) hs hR hRcard hm hk3 hcrit v hv1 hvm1
  have hdef := m6_modulusDefect_pos_of_norm_separation (k := k)
    (m6_punctured k s R) v hsep
  have hcard := m6_card_punctured (k := k) hR hRcard hm
  apply sumset_dilatedCompl_eq_univ_of_modulusDefect_pos
  · rw [hcard]
  · exact hdef

/-! **Sumset consequence of the criterion.**  At `k ≥ k0(s)` the strict
frequency separation gives a positive modulus defect, so `A + v·comp A` is
the whole group for every unit `v ≠ ±1`. -/

lemma m6_fourierSum_translate (A : Finset (ZMod (2 * k))) (u ξ : ZMod (2 * k)) :
    fourierSum (A.image fun x => x + u) ξ =
      ZMod.stdAddChar (u * ξ) * fourierSum A ξ := by
  simpa using repair_fourierSum_affine (n := 2 * k) A (1 : (ZMod (2 * k))ˣ) u ξ

lemma m6_fourierSum_one_ne_zero_of_criterion {s : ℕ} {R : Finset ℕ}
    (hs : 1 ≤ s) (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hRcard : R.card = s)
    (hm : k + s ≤ 2 * k) (hk3 : 3 ≤ k) (hcrit : puncturedCriterion s k) :
    fourierSum (m6_punctured k s R) (1 : ZMod (2 * k)) ≠ 0 := by
  have hgt := m6_norm_fourierSum_one_gt_of_criterion (k := k) hR hRcard hm hk3 hcrit
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hcsc : 0 < 1 / Real.sin (3 * theta k) :=
    (one_div_pos.mpr (m6_sin_three_theta_pos (k := k) hk3))
  have hpos : 0 < ‖fourierSum (m6_punctured k s R) (1 : ZMod (2 * k))‖ := by
    linarith
  intro hzero
  rw [hzero, norm_zero] at hpos
  exact lt_irrefl _ hpos

/-! **The exceptional multiplier `v = -1`.**  For a half-set `A = J \ R`
with `S_A(1) ≠ 0`, the missing elements of `A - comp A` are exactly the
periods of `A`; nonvanishing of the first Fourier coefficient forces the
only period to be `0`, so the missing set is `{0}`. -/

/-- The `v = -1` branch: under the scalar criterion, the only missing element of
`A - (Z/2kZ \ A)` is `0`. -/
theorem m6_missing_neg_one_iff {s : ℕ} {R : Finset ℕ}
    (hs : 1 ≤ s) (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hRcard : R.card = s)
    (hm : k + s ≤ 2 * k) (hk3 : 3 ≤ k) (hcrit : puncturedCriterion s k)
    (u : ZMod (2 * k)) :
    u ∉ sumset (m6_punctured k s R)
        ((univ \ m6_punctured k s R).image
          (ZModInstantiation.mulUnitAddEquiv (-1 : (ZMod (2 * k))ˣ))) ↔
      u = 0 := by
  classical
  constructor
  · intro hmiss
    let A := m6_punctured k s R
    have hstab := (missing_iff_affine_stabilizer A (univ \ A) rfl
      (ZModInstantiation.mulUnitAddEquiv (-1 : (ZMod (2 * k))ˣ)) u).mp hmiss
    have hstab' : A.image (fun a : ZMod (2 * k) => a + u) = A := by
      simpa [ZModInstantiation.mulUnitAddEquiv, add_comm] using hstab
    have hS0 : fourierSum A (1 : ZMod (2 * k)) ≠ 0 :=
      m6_fourierSum_one_ne_zero_of_criterion (k := k) hs hR hRcard hm hk3 hcrit
    have heq : ZMod.stdAddChar (u * (1 : ZMod (2 * k))) *
        fourierSum A (1 : ZMod (2 * k)) = fourierSum A (1 : ZMod (2 * k)) := by
      rw [← m6_fourierSum_translate A u 1, hstab']
    have heq' : ZMod.stdAddChar (u * (1 : ZMod (2 * k))) *
        fourierSum A (1 : ZMod (2 * k)) =
        (1 : ℂ) * fourierSum A (1 : ZMod (2 * k)) := by
      simpa using heq
    have hchar : ZMod.stdAddChar (u * (1 : ZMod (2 * k))) = 1 :=
      mul_right_cancel₀ hS0 heq'
    have hu : u * (1 : ZMod (2 * k)) = 0 := by
      apply ZMod.injective_stdAddChar (N := 2 * k)
      simpa using hchar
    simpa using hu
  · intro hu hmem
    subst u
    rw [mem_sumset] at hmem
    rcases hmem with ⟨a, ha, b, hb, hab⟩
    rcases mem_image.mp hb with ⟨c, hc, rfl⟩
    have hcA : c ∉ m6_punctured k s R := (mem_sdiff.mp hc).2
    have hce : ZModInstantiation.mulUnitAddEquiv (-1 : (ZMod (2 * k))ˣ) c = -c := by
      simp [ZModInstantiation.mulUnitAddEquiv]
    rw [hce] at hab
    have hac : a = c := by linear_combination hab
    subst c
    exact hcA ha

lemma m6_sub_natCast_eq (m j : ℕ) (hm : m ≤ 2 * k) (hj : j ≤ m - 1) :
    (((m - 1 : ℕ)) : ZMod (2 * k)) - ((j : ℕ) : ZMod (2 * k)) =
      (((m - 1 - j : ℕ)) : ZMod (2 * k)) := by
  have hk := m6_pos_k (k := k)
  have hc : m - 1 < 2 * k := by omega
  have hj2 : j < 2 * k := by omega
  have hval : ((((m - 1 : ℕ)) : ZMod (2 * k)) -
      ((j : ℕ) : ZMod (2 * k))).val = (m - 1) - j := by
    have hle : (((j : ℕ) : ZMod (2 * k))).val ≤ m - 1 := by
      rwa [ZMod.val_natCast_of_lt hj2]
    have h := val_natCast_sub_of_le (k := k) (c := m - 1)
      (x := ((j : ℕ) : ZMod (2 * k))) hc hle
    rwa [ZMod.val_natCast_of_lt hj2] at h
  calc
    (((m - 1 : ℕ)) : ZMod (2 * k)) - ((j : ℕ) : ZMod (2 * k)) =
        (((((((m - 1 : ℕ)) : ZMod (2 * k)) -
          ((j : ℕ) : ZMod (2 * k))).val : ℕ)) : ZMod (2 * k)) :=
      (ZMod.natCast_zmod_val _).symm
    _ = (((m - 1 - j : ℕ)) : ZMod (2 * k)) := by rw [hval]

lemma m6_image_reflection_interval {m : ℕ} (hm : m ≤ 2 * k) :
    (m6_interval k m).image
        (fun x : ZMod (2 * k) => (((m - 1 : ℕ)) : ZMod (2 * k)) - x) =
      m6_interval k m := by
  classical
  rw [m6_interval, Finset.image_image]
  simp only [Function.comp_def]
  have hcongr : (Finset.range m).image
        (fun j : ℕ => (((m - 1 : ℕ)) : ZMod (2 * k)) - ((j : ℕ) : ZMod (2 * k))) =
      (Finset.range m).image
        (fun j : ℕ => (((m - 1 - j : ℕ)) : ZMod (2 * k))) := by
    apply Finset.image_congr
    intro j hj
    have hjlt := mem_range.mp hj
    exact m6_sub_natCast_eq (k := k) m j hm (by omega)
  rw [hcongr]
  have hmap : (Finset.range m).image (fun j : ℕ => m - 1 - j) = Finset.range m := by
    ext x
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hx
      refine ⟨m - 1 - x, ?_, ?_⟩ <;> omega
  calc
    (Finset.range m).image
        (fun j : ℕ => (((m - 1 - j : ℕ)) : ZMod (2 * k))) =
        ((Finset.range m).image (fun j : ℕ => m - 1 - j)).image
          (fun j : ℕ => (j : ZMod (2 * k))) := by
      rw [Finset.image_image]
      rfl
    _ = (Finset.range m).image (fun j : ℕ => (j : ZMod (2 * k))) := by rw [hmap]
    _ = m6_interval k m := rfl

/-- Palindromicity of the hole set `R` inside `{0,...,k+s-1}`. -/
def m6_palindromic (k s : ℕ) (R : Finset ℕ) : Prop :=
  R.image (fun r : ℕ => k + s - 1 - r) = R

lemma m6_reflection_image_punctured_of_palindromic {s : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hm : k + s ≤ 2 * k)
    (hpal : m6_palindromic k s R) :
    (m6_punctured k s R).image
        (fun x : ZMod (2 * k) => (((k + s - 1 : ℕ)) : ZMod (2 * k)) - x) =
      m6_punctured k s R := by
  classical
  have hsub := m6_Rcast_subset_interval (k := k) (s := s) hR
  have hJ := m6_image_reflection_interval (k := k) (m := k + s) hm
  have hrefl_inj : Function.Injective
      (fun x : ZMod (2 * k) => (((k + s - 1 : ℕ)) : ZMod (2 * k)) - x) := by
    intro a b h
    have h' : (((k + s - 1 : ℕ)) : ZMod (2 * k)) - a =
        (((k + s - 1 : ℕ)) : ZMod (2 * k)) - b := h
    have h'' := congrArg (fun z : ZMod (2 * k) =>
      (((k + s - 1 : ℕ)) : ZMod (2 * k)) - z) h'
    simpa using h''
  have hRrefl : (R.image fun r : ℕ => (r : ZMod (2 * k))).image
        (fun x : ZMod (2 * k) => (((k + s - 1 : ℕ)) : ZMod (2 * k)) - x) =
      R.image fun r : ℕ => (r : ZMod (2 * k)) := by
    rw [Finset.image_image]
    simp only [Function.comp_def]
    have hcongr : R.image
          (fun r : ℕ => (((k + s - 1 : ℕ)) : ZMod (2 * k)) - ((r : ℕ) : ZMod (2 * k))) =
        R.image (fun r : ℕ => (((k + s - 1 - r : ℕ)) : ZMod (2 * k))) := by
      apply Finset.image_congr
      intro r hr
      have hrI := (mem_Icc.mp (hR hr)).2
      exact m6_sub_natCast_eq (k := k) (k + s) r hm (by omega)
    rw [hcongr]
    calc
      R.image (fun r : ℕ => (((k + s - 1 - r : ℕ)) : ZMod (2 * k))) =
          (R.image (fun r : ℕ => k + s - 1 - r)).image
            (fun r : ℕ => (r : ZMod (2 * k))) := by
        rw [Finset.image_image]
        rfl
      _ = R.image (fun r : ℕ => (r : ZMod (2 * k))) := by rw [hpal]
  unfold m6_punctured
  rw [Finset.image_sdiff _ _ hrefl_inj, hJ, hRrefl]

/-- The scalar criterion together with absence of reflection stabilizers gives
the full sumset property for the non-antipodal punctured interval. -/
theorem m6_isSumsetProperty_of_criterion_of_no_reflection {s : ℕ} {R : Finset ℕ}
    (hs : 1 ≤ s) (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hRcard : R.card = s)
    (hm : k + s ≤ 2 * k) (hk3 : 3 ≤ k) (hcrit : puncturedCriterion s k)
    (hno : ∀ lam : ZMod (2 * k),
      (m6_punctured k s R).image (fun x => lam - x) ≠ m6_punctured k s R) :
    IsSumsetProperty (m6_punctured k s R) := by
  classical
  let A := m6_punctured k s R
  apply isSumsetProperty_of_affine_rigid
  intro v u hfix
  by_cases hv1 : v = 1
  · subst v
    simp only [Units.val_one, one_mul] at hfix
    refine ⟨rfl, ?_⟩
    have hmiss : u ∉ sumset A ((univ \ A).image
        (ZModInstantiation.mulUnitAddEquiv (-1 : (ZMod (2 * k))ˣ))) := by
      apply (missing_iff_affine_stabilizer A (univ \ A) rfl
        (ZModInstantiation.mulUnitAddEquiv (-1 : (ZMod (2 * k))ˣ)) u).mpr
      simpa [ZModInstantiation.mulUnitAddEquiv, add_comm] using hfix
    exact (m6_missing_neg_one_iff (k := k) hs hR hRcard hm hk3 hcrit u).mp
      (by simpa [A] using hmiss)
  · by_cases hvm1 : v = -1
    · subst v
      exfalso
      have hrefl : A.image (fun x : ZMod (2 * k) => u - x) = A := by
        simpa [A, Units.val_neg, Units.val_one, neg_one_mul, sub_eq_add_neg, add_comm] using hfix
      exact hno u (by simpa [A] using hrefl)
    · exfalso
      let w : (ZMod (2 * k))ˣ := -v
      have hw1 : w ≠ 1 := by
        intro h
        apply hvm1
        have h' := congrArg (fun z : (ZMod (2 * k))ˣ => -z) h
        simpa [w] using h'
      have hwm1 : w ≠ -1 := by
        intro h
        apply hv1
        have h' := congrArg (fun z : (ZMod (2 * k))ˣ => -z) h
        simpa [w] using h'
      have huniv := m6_sumset_eq_univ_of_criterion (k := k) hs hR hRcard hm hk3 hcrit
        w hw1 hwm1
      have hmiss : u ∉ sumset A ((univ \ A).image
          (ZModInstantiation.mulUnitAddEquiv w)) := by
        apply (missing_iff_affine_stabilizer A (univ \ A) rfl
          (ZModInstantiation.mulUnitAddEquiv w) u).mpr
        have himg : A.image (fun a : ZMod (2 * k) =>
              u - (ZModInstantiation.mulUnitAddEquiv w) a) =
            A.image (fun a : ZMod (2 * k) => (v : ZMod (2 * k)) * a + u) := by
          apply Finset.image_congr
          intro a ha
          dsimp [ZModInstantiation.mulUnitAddEquiv]
          have hwval : (w : ZMod (2 * k)) = -(v : ZMod (2 * k)) := by
            simp [w]
          rw [hwval, neg_mul, sub_neg_eq_add, add_comm]
        rw [himg]
        exact hfix
      have hmem : u ∈ sumset A ((univ \ A).image
          (ZModInstantiation.mulUnitAddEquiv w)) := by
        have hcomp : dilatedCompl A w =
            (univ \ A).image (ZModInstantiation.mulUnitAddEquiv w) := by
          unfold dilatedCompl
          rw [Finset.compl_eq_univ_sdiff]
          rfl
        rw [← hcomp, huniv]
        exact mem_univ u
      exact hmiss hmem

/-! **Palindromic holes obstruct the sumset property.**  If
`R = (k+s-1) - R`, the reflection `x ↦ (k+s-1) - x` preserves `A`, so the
residue `k+s-1` is missing from `A + comp A`. -/

/-- Palindromic hole sets admit the reflection `x ↦ k+s-1-x`, so they fail the
sumset property. -/
theorem m6_not_isSumsetProperty_of_palindromic {s : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hm : k + s ≤ 2 * k) (hk2 : 2 ≤ k)
    (hpal : m6_palindromic k s R) :
    ¬ IsSumsetProperty (m6_punctured k s R) := by
  classical
  intro hSP
  let A := m6_punctured k s R
  let lam : ZMod (2 * k) := ((k + s - 1 : ℕ) : ZMod (2 * k))
  have hstab : A.image (fun x : ZMod (2 * k) => lam - x) = A :=
    m6_reflection_image_punctured_of_palindromic (k := k) hR hm hpal
  have hmiss : lam ∉ sumset A ((univ \ A).image
      (ZModInstantiation.mulUnitAddEquiv (1 : (ZMod (2 * k))ˣ))) := by
    apply (missing_iff_affine_stabilizer A (univ \ A) rfl
      (ZModInstantiation.mulUnitAddEquiv (1 : (ZMod (2 * k))ˣ)) lam).mpr
    simpa [ZModInstantiation.mulUnitAddEquiv, lam] using hstab
  have hbad := (hSP (1 : (ZMod (2 * k))ˣ) lam).mp hmiss
  exact unit_one_ne_neg_one (k := k) hk2 hbad.1

lemma m6_mem_interval {m : ℕ} (hm : m ≤ 2 * k) (x : ZMod (2 * k)) :
    x ∈ m6_interval k m ↔ x.val < m := by
  classical
  constructor
  · intro hx
    rw [m6_interval, mem_image] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [mem_range] at hj
    rw [ZMod.val_natCast_of_lt (by omega : j < 2 * k)]
    exact hj
  · intro hx
    rw [m6_interval, mem_image]
    exact ⟨x.val, mem_range.mpr hx, ZMod.natCast_zmod_val x⟩

/-- The long tail `{k+s,...,2k-1}` of the complement of `A = J \ R`. -/
def m6_tail (k s : ℕ) : Finset (ZMod (2 * k)) :=
  (Finset.Icc (k + s) (2 * k - 1)).image fun y : ℕ => (y : ZMod (2 * k))

lemma m6_mem_tail {s : ℕ} (x : ZMod (2 * k)) :
    x ∈ m6_tail k s ↔ k + s ≤ x.val ∧ x.val ≤ 2 * k - 1 := by
  classical
  have hk := m6_pos_k (k := k)
  unfold m6_tail
  have hsub : Finset.Icc (k + s) (2 * k - 1) ⊆ Finset.range (2 * k) := by
    intro y hy
    rw [mem_range]
    have hyb := (mem_Icc.mp hy).2
    omega
  rw [mem_image_natCast hsub, mem_Icc]

lemma m6_tail_eq_range_image {s : ℕ} (hk2s : 2 * s < k) :
    m6_tail k s = (Finset.range (k - s)).image
      (fun i : ℕ => (((k + s + i : ℕ)) : ZMod (2 * k))) := by
  classical
  ext x
  rw [m6_mem_tail, mem_image]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨x.val - (k + s), mem_range.mpr (by omega), ?_⟩
    have h : k + s + (x.val - (k + s)) = x.val := by omega
    rw [h, ZMod.natCast_zmod_val x]
  · rintro ⟨i, hi, rfl⟩
    have hilt := mem_range.mp hi
    rw [ZMod.val_natCast_of_lt (by omega : k + s + i < 2 * k)]
    omega

lemma m6_image_reflection_tail {s : ℕ} (hk2s : 2 * s < k)
    (lam : ZMod (2 * k)) :
    (m6_tail k s).image (fun x : ZMod (2 * k) => lam - x) =
      (Finset.range (k - s)).image
        (fun j : ℕ => (lam - ((2 * k - 1 : ℕ) : ZMod (2 * k))) + (j : ZMod (2 * k))) := by
  classical
  have hk := m6_pos_k (k := k)
  rw [m6_tail_eq_range_image (k := k) (s := s) hk2s, Finset.image_image]
  simp only [Function.comp_def]
  have hcongr : (Finset.range (k - s)).image
        (fun i : ℕ => lam - (((k + s + i : ℕ)) : ZMod (2 * k))) =
      (Finset.range (k - s)).image
        (fun i : ℕ => (lam - ((2 * k - 1 : ℕ) : ZMod (2 * k))) +
          (((k - s - 1 - i : ℕ)) : ZMod (2 * k))) := by
    apply Finset.image_congr
    intro i hi
    have hilt := mem_range.mp hi
    let j := k - s - 1 - i
    have hnat : k + s + i = (2 * k - 1) - j := by dsimp [j]; omega
    have hjs : j ≤ 2 * k - 1 := by dsimp [j]; omega
    have hsub := m6_sub_natCast_eq (k := k) (m := 2 * k) (j := j)
      (le_refl (2 * k)) hjs
    dsimp only
    rw [hnat, ← hsub]
    ring
  rw [hcongr]
  have hrev : (Finset.range (k - s)).image (fun i : ℕ => k - s - 1 - i) =
      Finset.range (k - s) := by
    ext j
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro hj
      refine ⟨k - s - 1 - j, ?_, ?_⟩ <;> omega
  have himg2 : (Finset.range (k - s)).image
        (fun i : ℕ => (lam - ((2 * k - 1 : ℕ) : ZMod (2 * k))) +
          (((k - s - 1 - i : ℕ)) : ZMod (2 * k))) =
      ((Finset.range (k - s)).image (fun i : ℕ => k - s - 1 - i)).image
        (fun j : ℕ => (lam - ((2 * k - 1 : ℕ) : ZMod (2 * k))) +
          (j : ZMod (2 * k))) := by
    rw [Finset.image_image]
    rfl
  rw [himg2, hrev]

lemma m6_R_subset_range {s : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hm : k + s ≤ 2 * k) :
    R ⊆ Finset.range (2 * k) := by
  intro r hr
  rw [mem_range]
  have hr1 := (mem_Icc.mp (hR hr)).1
  have hr2 := (mem_Icc.mp (hR hr)).2
  omega

lemma m6_mem_compl_punctured {s : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hm : k + s ≤ 2 * k)
    (x : ZMod (2 * k)) :
    x ∈ (m6_punctured k s R)ᶜ ↔ x.val ∈ R ∨ k + s ≤ x.val := by
  classical
  have hRr := m6_R_subset_range (k := k) hR hm
  have hJ := m6_mem_interval (k := k) (m := k + s) hm x
  rw [Finset.mem_compl, m6_punctured, mem_sdiff]
  change ¬ (x ∈ m6_interval k (k + s) ∧
      x ∉ R.image (fun r : ℕ => (r : ZMod (2 * k)))) ↔ _
  rw [hJ, mem_image_natCast hRr]
  constructor
  · intro h
    by_cases hlt : x.val < k + s
    · left
      by_contra hnot
      exact h ⟨hlt, hnot⟩
    · right
      omega
  · rintro (hRmem | hge) ⟨hlt, hnot⟩
    · exact hnot hRmem
    · omega

lemma m6_card_arc (a : ZMod (2 * k)) {L : ℕ} (hL : L ≤ 2 * k) :
    ((Finset.range L).image (fun j : ℕ => a + (j : ZMod (2 * k)))).card = L := by
  classical
  rw [card_image_of_injOn]
  · exact card_range L
  · intro i hi j hj hij
    have hi' : i < L := mem_range.mp hi
    have hj' : j < L := mem_range.mp hj
    have hcast : ((i : ℕ) : ZMod (2 * k)) = ((j : ℕ) : ZMod (2 * k)) := by
      have h' := add_left_cancel hij
      simpa using h'
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (by omega : i < 2 * k),
      ZMod.val_natCast_of_lt (by omega : j < 2 * k)] at hv
    exact hv

lemma m6_arc_eq_tail_of_subset_compl {s : ℕ} {R : Finset ℕ}
    (hs : 1 ≤ s) (hk2s : 2 * s < k)
    (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hRcard : R.card = s)
    (hm : k + s ≤ 2 * k) (a : ZMod (2 * k))
    (hsub : (Finset.range (k - s)).image
        (fun j : ℕ => a + (j : ZMod (2 * k))) ⊆ (m6_punctured k s R)ᶜ) :
    a = ((k + s : ℕ) : ZMod (2 * k)) ∧
      (Finset.range (k - s)).image (fun j : ℕ => a + (j : ZMod (2 * k))) =
        m6_tail k s := by
  classical
  have hk := m6_pos_k (k := k)
  let L := k - s
  have hLpos : 0 < L := by dsimp [L]; omega
  have hLle2k : L ≤ 2 * k := by dsimp [L]; omega
  have hLle_k : L ≤ k := by dsimp [L]; omega
  let r := a.val
  have hrlt : r < 2 * k := ZMod.val_lt a
  have hCop : ∀ j < L, (a + (j : ZMod (2 * k))) ∈ (m6_punctured k s R)ᶜ := by
    intro j hj
    exact hsub (mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩)
  have hRr := m6_R_subset_range (k := k) hR hm
  have hRmem_bound : ∀ h ∈ R, 1 ≤ h ∧ h ≤ k + s - 2 := by
    intro h hh
    exact mem_Icc.mp (hR hh)
  have hL_gt_s : s < L := by dsimp [L]; omega
  -- No-wrap case
  by_cases hwrap : r + L ≤ 2 * k
  · -- arc elements do not wrap.
    have ha_mem_C : a ∈ (m6_punctured k s R)ᶜ := by
      simpa using hCop 0 hLpos
    have hr_ge1 : 1 ≤ r := by
      have hC := (m6_mem_compl_punctured (k := k) hR hm a).mp ha_mem_C
      rcases hC with hRr' | hge
      · have hb := hRmem_bound r hRr'
        exact hb.1
      · omega
    -- show `r` cannot be below `k+s`.
    have hr_ge_ks : k + s ≤ r := by
      by_contra hnot
      have hr_le : r ≤ k + s - 1 := by omega
      let j0 := k + s - 1 - r
      by_cases hj0 : j0 < L
      · have hmem := hCop j0 hj0
        have hval : (a + (j0 : ZMod (2 * k))).val = k + s - 1 := by
          have hadd_lt : r + j0 < 2 * k := by dsimp [j0]; omega
          rw [val_add_natCast_of_lt (k := k) (x := a) (d := j0) (by omega) hadd_lt]
          dsimp [j0]; omega
        rw [m6_mem_compl_punctured (k := k) hR hm] at hmem
        rw [hval] at hmem
        rcases hmem with hRr' | hge
        · have hb := hRmem_bound _ hRr'
          omega
        · omega
      · -- whole arc lies below k+s and hence inside R.
        have harc_sub_R : (Finset.range L).image
              (fun j : ℕ => a + (j : ZMod (2 * k))) ⊆
            R.image (fun h : ℕ => (h : ZMod (2 * k))) := by
          intro x hx
          rcases mem_image.mp hx with ⟨j, hj, rfl⟩
          have hjlt := mem_range.mp hj
          have hj_ge : L ≤ j0 := by omega
          have hlt_ks : r + j ≤ k + s - 2 := by
            dsimp [j0] at hj_ge
            omega
          have hadd_lt : r + j < 2 * k := by omega
          have hval : (a + (j : ZMod (2 * k))).val = r + j := by
            rw [val_add_natCast_of_lt (k := k) (x := a) (d := j) (by omega) hadd_lt]
          have hC := (m6_mem_compl_punctured (k := k) hR hm
            (a + (j : ZMod (2 * k)))).mp (hCop j hjlt)
          rw [hval] at hC
          have hRmem : r + j ∈ R := by
            rcases hC with h | hge
            · exact h
            · omega
          exact mem_image.mpr ⟨r + j, hRmem, by rw [← hval, ZMod.natCast_zmod_val]⟩
        have hcardarc := m6_card_arc (k := k) a hLle2k
        have hcardR := m6_card_Rcast (k := k) (s := s) hR hm
        have hcard_le := card_le_card harc_sub_R
        rw [hcardarc, hcardR, hRcard] at hcard_le
        omega
    have hr_eq : r = k + s := by
      have hrle : r ≤ k + s := by dsimp [L] at hwrap; omega
      omega
    have ha_eq : a = ((k + s : ℕ) : ZMod (2 * k)) := by
      rw [← ZMod.natCast_zmod_val a]
      exact congrArg (fun x : ℕ => (x : ZMod (2 * k))) hr_eq
    refine ⟨ha_eq, ?_⟩
    rw [ha_eq]
    rw [m6_tail_eq_range_image (k := k) (s := s) hk2s]
    apply Finset.image_congr
    intro j hj
    push_cast
    ring
  · -- Wrap case: the arc contains `0`.
    have hgt : 2 * k < r + L := by omega
    let j0 := 2 * k - r
    have hj0_pos : 0 < j0 := by dsimp [j0]; omega
    have hj0_lt : j0 < L := by dsimp [j0]; omega
    have hmem := hCop j0 hj0_lt
    have hval : (a + (j0 : ZMod (2 * k))).val = 0 := by
      have h := val_add_natCast_of_le (k := k) (x := a) (d := j0)
        (by omega : j0 < 2 * k) (by dsimp [j0]; omega)
      rw [h]
      dsimp [j0]
      omega
    rw [m6_mem_compl_punctured (k := k) hR hm] at hmem
    rw [hval] at hmem
    rcases hmem with hR0 | hge
    · have hb := hRmem_bound _ hR0
      omega
    · omega

lemma m6_reflection_complement {s : ℕ} {R : Finset ℕ} (lam : ZMod (2 * k))
    (hfix : (m6_punctured k s R).image (fun x : ZMod (2 * k) => lam - x) =
      m6_punctured k s R) :
    ((m6_punctured k s R)ᶜ).image (fun x : ZMod (2 * k) => lam - x) =
      (m6_punctured k s R)ᶜ := by
  classical
  let A := m6_punctured k s R
  let refl : ZMod (2 * k) → ZMod (2 * k) := fun x => lam - x
  have hinv : ∀ x, refl (refl x) = x := by intro x; dsimp [refl]; abel
  have hA : A.image refl = A := hfix
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hxC, hxy⟩
    rw [Finset.mem_compl] at hxC ⊢
    intro hyA
    have hyimg : y ∈ A.image refl := by rw [hA]; exact hyA
    rcases mem_image.mp hyimg with ⟨a, haA, hay⟩
    have hax : a = x := by
      have h' := congrArg refl hay
      have h'a : a = refl y := by simpa [hinv] using h'
      have hxy' : refl y = x := by rw [← hxy]; exact hinv x
      exact h'a.trans hxy'
    exact hxC (hax ▸ haA)
  · intro hyC
    rw [Finset.mem_compl] at hyC
    refine ⟨refl y, ?_, hinv y⟩
    rw [Finset.mem_compl]
    intro hreflA
    have hmem : refl y ∈ A.image refl := by rw [hA]; exact hreflA
    rcases mem_image.mp hmem with ⟨a, haA, hay⟩
    have hay' : a = y := by
      apply_fun refl at hay
      simpa [hinv] using hay
    exact hyC (hay' ▸ haA)

/-! **Reflection classification.**  If a reflection `x ↦ λ - x` stabilizes
`A = J \ R` and `2s < k`, the complement contains the tail
`B = {k+s,...,2k-1}` of length `k-s > s`.  Hence `B` is the unique longest
run of the complement, the reflection preserves `B`, forcing
`λ = k+s-1`; it then preserves `A` exactly when `R` is palindromic. -/

theorem m6_reflection_stabilizer_parameter_and_palindromic {s : ℕ} {R : Finset ℕ}
    (hs : 1 ≤ s) (hk2s : 2 * s < k)
    (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hRcard : R.card = s)
    (hm : k + s ≤ 2 * k) (lam : ZMod (2 * k))
    (hfix : (m6_punctured k s R).image (fun x : ZMod (2 * k) => lam - x) =
      m6_punctured k s R) :
    lam = ((k + s - 1 : ℕ) : ZMod (2 * k)) ∧ m6_palindromic k s R := by
  classical
  have hk := m6_pos_k (k := k)
  let A := m6_punctured k s R
  let refl : ZMod (2 * k) → ZMod (2 * k) := fun x => lam - x
  have hfixA : A.image refl = A := hfix
  have hfixC : Aᶜ.image refl = Aᶜ := m6_reflection_complement (k := k) lam hfixA
  have hBsubC : m6_tail k s ⊆ Aᶜ := by
    intro x hx
    have hx' := (m6_mem_tail (k := k) (s := s) x).mp hx
    rw [show Aᶜ = (m6_punctured k s R)ᶜ from rfl]
    rw [m6_mem_compl_punctured (k := k) hR hm]
    exact Or.inr hx'.1
  -- The image of the tail under `refl` is a length-`k-s` arc.
  let a : ZMod (2 * k) := lam - ((2 * k - 1 : ℕ) : ZMod (2 * k))
  have harc_img : (m6_tail k s).image refl =
      (Finset.range (k - s)).image
        (fun j : ℕ => a + (j : ZMod (2 * k))) := by
    simpa [refl, a] using m6_image_reflection_tail (k := k) (s := s) hk2s lam
  have harc_sub_C : (Finset.range (k - s)).image
      (fun j : ℕ => a + (j : ZMod (2 * k))) ⊆ Aᶜ := by
    rw [← harc_img]
    rw [← hfixC]
    exact Finset.image_subset_image hBsubC
  obtain ⟨ha_eq, harc_eq_tail⟩ :=
    m6_arc_eq_tail_of_subset_compl (k := k) hs hk2s hR hRcard hm a harc_sub_C
  have hlam : lam = ((k + s - 1 : ℕ) : ZMod (2 * k)) := by
    have hbase : a = ((k + s : ℕ) : ZMod (2 * k)) := ha_eq
    have hsum : k + s + (2 * k - 1) = (k + s - 1) + 2 * k := by omega
    calc
      lam = a + ((2 * k - 1 : ℕ) : ZMod (2 * k)) := by
        dsimp [a]; abel
      _ = ((k + s : ℕ) : ZMod (2 * k)) + ((2 * k - 1 : ℕ) : ZMod (2 * k)) := by rw [hbase]
      _ = (((k + s) + (2 * k - 1) : ℕ) : ZMod (2 * k)) := by push_cast; ring
      _ = (((k + s - 1) + 2 * k : ℕ) : ZMod (2 * k)) := by rw [hsum]
      _ = ((k + s - 1 : ℕ) : ZMod (2 * k)) := by
        rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  -- Palindromicity of `R`.
  have hRstep : ∀ r ∈ R, k + s - 1 - r ∈ R := by
    intro r hr
    have hrI := mem_Icc.mp (hR hr)
    have hr2k : r < 2 * k := by
      have := m6_R_subset_range (k := k) hR hm hr
      exact mem_range.mp this
    have hcastC : ((r : ℕ) : ZMod (2 * k)) ∈ Aᶜ := by
      rw [show Aᶜ = (m6_punctured k s R)ᶜ from rfl]
      rw [m6_mem_compl_punctured (k := k) hR hm, ZMod.val_natCast_of_lt hr2k]
      exact Or.inl hr
    have hreflC : refl ((r : ℕ) : ZMod (2 * k)) ∈ Aᶜ := by
      rw [← hfixC]
      exact mem_image.mpr ⟨((r : ℕ) : ZMod (2 * k)), hcastC, rfl⟩
    have hsubeq : refl ((r : ℕ) : ZMod (2 * k)) =
        ((k + s - 1 - r : ℕ) : ZMod (2 * k)) := by
      dsimp [refl]
      rw [hlam]
      exact m6_sub_natCast_eq (k := k) (m := k + s) r hm (by omega)
    rw [hsubeq, m6_mem_compl_punctured (k := k) hR hm] at hreflC
    have hbound : k + s - 1 - r < 2 * k := by
      have := hrI.2
      omega
    rw [ZMod.val_natCast_of_lt hbound] at hreflC
    rcases hreflC with hRmem | hge
    · exact hRmem
    · omega
  refine ⟨hlam, ?_⟩
  unfold m6_palindromic
  have hsubR : R.image (fun r : ℕ => k + s - 1 - r) ⊆ R := by
    intro x hx
    rcases mem_image.mp hx with ⟨r, hr, rfl⟩
    exact hRstep r hr
  have hinj : Set.InjOn (fun r : ℕ => k + s - 1 - r) (R : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ h
    rcases mem_Icc.mp (hR hr₁) with ⟨h1a, h1b⟩
    rcases mem_Icc.mp (hR hr₂) with ⟨h2a, h2b⟩
    dsimp only at h
    omega
  have hcard : (R.image (fun r : ℕ => k + s - 1 - r)).card = R.card :=
    Finset.card_image_of_injOn hinj
  exact Finset.eq_of_subset_of_card_le hsubR (by rw [hcard])

lemma m6_k0_gt_two_mul_self (s : ℕ) (hs : 1 ≤ s) :
    ((2 * s : ℕ) : ℝ) < k0 s := by
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsqrt : 0 ≤ Real.sqrt (12 * (s : ℝ) ^ 2 + 3) := Real.sqrt_nonneg _
  have hge : (3 * Real.pi / 4) * (s : ℝ) ≤ k0 s := by
    dsimp [k0]
    have hsum : 3 * (s : ℝ) ≤ 3 * (s : ℝ) + Real.sqrt (12 * (s : ℝ) ^ 2 + 3) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ Real.pi / 4)
    calc
      (3 * Real.pi / 4) * (s : ℝ) = Real.pi / 4 * (3 * (s : ℝ)) := by ring
      _ ≤ Real.pi / 4 * (3 * (s : ℝ) + Real.sqrt (12 * (s : ℝ) ^ 2 + 3)) := hmul
  have hfac : (2 : ℝ) < 3 * Real.pi / 4 := by nlinarith [Real.pi_gt_d2]
  calc
    ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) := by push_cast; ring
    _ < (3 * Real.pi / 4) * (s : ℝ) := mul_lt_mul_of_pos_right hfac hsR
    _ ≤ k0 s := hge

/-! **The full non-antipodal theorem.**  Combining the strict frequency-1
separation at `k ≥ k0(s)`, the `v = ±1` branches, and the reflection
classification yields
`IsSumsetProperty (J \ R) ↔ ¬ m6_palindromic k s R`. -/

/-- Full non-antipodal punctured-interval theorem at the closed-form threshold:
`A = J \ R` has the sumset property iff `R` is not palindromic. -/
theorem m6_isSumsetProperty_iff_of_k0 {s : ℕ} {R : Finset ℕ}
    (hs : 1 ≤ s) (hR : R ⊆ Finset.Icc 1 (k + s - 2)) (hRcard : R.card = s)
    (hk : k0 s ≤ (k : ℝ)) :
    IsSumsetProperty (m6_punctured k s R) ↔ ¬ m6_palindromic k s R := by
  have hcrit := punctured_threshold s hs k hk
  have hk5R : (5 : ℝ) < (k : ℝ) := lt_of_lt_of_le (k0_gt_five s hs) hk
  have hk5 : 5 < k := by exact_mod_cast hk5R
  have hk6 : 6 ≤ k := by omega
  have hk2sR : ((2 * s : ℕ) : ℝ) < (k : ℝ) :=
    lt_of_lt_of_le (m6_k0_gt_two_mul_self s hs) hk
  have hk2s : 2 * s < k := by exact_mod_cast hk2sR
  have hm : k + s ≤ 2 * k := by omega
  constructor
  · intro hSP hpal
    exact m6_not_isSumsetProperty_of_palindromic (k := k) hR hm (by omega) hpal hSP
  · intro hnp
    apply m6_isSumsetProperty_of_criterion_of_no_reflection (k := k) hs hR hRcard hm
      (by omega) hcrit
    intro lam hfix
    have hres := m6_reflection_stabilizer_parameter_and_palindromic (k := k)
      hs hk2s hR hRcard hm lam hfix
    exact hnp hres.2

end Helpers

end PuncturedIntervalSumsets


/-!
# Chapter 11. Antipodal hole sets

*Source module: `PuncturedIntervalAntipodalHoles.lean`.*

For `A_H = (I \ H) ∪ (H+k)` the complement is the translate `A_H + k`.
This chapter proves:

* the exact spectrum: `S_{A_H}(ξ) = 0` at nonzero even frequencies, and at
  odd frequencies the exponential formula with modulus bounds
  `csc θ_ξ ± 2|H|`;
* uniform spectral separation under the cosecant gap
  `csc(π/(2k)) - csc(3π/(2k)) > 4|H|`, with sufficient conditions
  `k ≥ 10|H|` and `k ≥ 3π|H| + 1`;
* the exact parity criterion for a reflection `e_{λ,-1}` to stabilise `A_H`,
  and the consequences for the sumset property, strong dichotomy and
  uniqueness of the polarity `e_{k,1}`;
* the palindromic modulus formula and the reflection obstruction
  `e_{k-1,-1}` for palindromic `H`.
-/


/-!
# Antipodal hole-set theory (article Section "Antipodal hole sets")

This module completes the statements from the fused article concerning the
antipodal swapped-hole set
`A_H = (I \ H) ∪ (H + k) ⊆ ZMod (2k)` (`swappedHoles k H`):

* the exact Fourier spectrum (zero at nonzero even frequencies and the
  complex exponential formula at odd frequencies) together with the modulus
  bounds;
* uniform spectral separation for arbitrary `H` under the cosecant-gap
  hypothesis (in particular `k ≥ 10r` and `k ≥ 3πr + 1`), and the resulting
  sumset-property criteria;
* the exact reflection-symmetry criterion;
* the palindromic-hole modulus formula and the reflection obstruction.

No `sorry`, no custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

open Finset Complex
open scoped BigOperators

namespace PuncturedIntervalSumsets

variable {k : ℕ} [NeZero (2 * k)]

/-! ## Auxiliary basic lemmas -/

/-- The angle `θ_ξ = π ξ / (2k)` used for the antipodal Fourier formulas. -/
noncomputable def antipodal_angle (k t : ℕ) : ℝ :=
  (t : ℝ) * Real.pi / (2 * (k : ℝ))

lemma antipodal_angle_one (k : ℕ) : antipodal_angle k 1 = theta k := by
  simp [antipodal_angle, theta]

lemma antipodal_angle_pos {k t : ℕ} [NeZero (2 * k)] (ht : 0 < t) :
    0 < antipodal_angle k t := by
  have hk : 0 < k := halfInterval_pos
  dsimp [antipodal_angle]
  positivity

lemma antipodal_angle_lt_pi {k t : ℕ} [NeZero (2 * k)] (ht2 : t < 2 * k) :
    antipodal_angle k t < Real.pi := by
  have hk : 0 < k := halfInterval_pos
  dsimp [antipodal_angle]
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
  have htR : (t : ℝ) < 2 * (k : ℝ) := by exact_mod_cast ht2
  nlinarith [Real.pi_pos]

lemma antipodal_sin_angle_ne_zero {k t : ℕ} [NeZero (2 * k)]
    (ht0 : 0 < t) (ht2 : t < 2 * k) :
    Real.sin (antipodal_angle k t) ≠ 0 := by
  have hpos := antipodal_angle_pos (k := k) (t := t) ht0
  have hlt := antipodal_angle_lt_pi (k := k) (t := t) ht2
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'

lemma antipodal_zeta_pow_eq_exp_angle (k t : ℕ) (hk : 0 < k) :
    zeta k ^ t = Complex.exp (2 * (antipodal_angle k t : ℂ) * Complex.I) := by
  rw [zeta_pow_eq_exp k t hk]
  congr 1
  dsimp [antipodal_angle]
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  push_cast
  field_simp

lemma antipodal_zeta_pow_t_mul_k (k t : ℕ) (hk : 1 ≤ k) :
    zeta k ^ (t * k) = (-1) ^ t := by
  rw [pow_mul]
  exact pow_k_eq_neg_one_pow k t hk

lemma antipodal_stdAddChar_natCast (k t : ℕ) [NeZero (2 * k)] :
    ZMod.stdAddChar ((t : ℕ) : ZMod (2 * k)) = zeta k ^ t := by
  rw [zeta_pow_eq_exp k t (halfInterval_pos)]
  have hk : (k : ℂ) ≠ 0 := by
    have hk0 : 0 < k := halfInterval_pos
    exact_mod_cast (show k ≠ 0 by omega)
  have hcast : (((t : ℤ) : ZMod (2 * k))) = (t : ZMod (2 * k)) := by
    push_cast; rfl
  rw [← hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp [hk]

/-! ## Summing over `halfInterval`, `holeCast` and `holeShift` -/

lemma antipodal_sum_halfInterval (F : ZMod (2 * k) → ℂ) :
    (∑ x ∈ halfInterval k, F x) = ∑ a ∈ range k, F (a : ZMod (2 * k)) := by
  rw [halfInterval, Finset.sum_image]
  intro a ha b hb hab
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  have h := congrArg ZMod.val hab
  rw [ZMod.val_natCast_of_lt (by omega : a < 2 * k),
    ZMod.val_natCast_of_lt (by omega : b < 2 * k)] at h
  exact h

lemma antipodal_sum_holeCast {H : Finset ℕ} (hH : H ⊆ range k)
    (F : ZMod (2 * k) → ℂ) :
    (∑ x ∈ holeCast k H, F x) = ∑ h ∈ H, F (h : ZMod (2 * k)) := by
  rw [holeCast, Finset.sum_image]
  intro a ha b hb hab
  have ha' := mem_range.mp (hH ha)
  have hb' := mem_range.mp (hH hb)
  have h := congrArg ZMod.val hab
  rw [ZMod.val_natCast_of_lt (by omega : a < 2 * k),
    ZMod.val_natCast_of_lt (by omega : b < 2 * k)] at h
  exact h

lemma antipodal_sum_holeShift {H : Finset ℕ} (hH : H ⊆ range k)
    (F : ZMod (2 * k) → ℂ) :
    (∑ x ∈ holeShift k H, F x) =
      ∑ h ∈ H, F ((h : ZMod (2 * k)) + (k : ZMod (2 * k))) := by
  rw [holeShift, Finset.sum_image]
  intro a ha b hb hab
  have ha' := val_holeShift (k := k) (H := H) ha hH
  have hb' := val_holeShift (k := k) (H := H) hb hH
  have h := congrArg ZMod.val hab
  rw [ha', hb'] at h
  omega

/-- Raw Fourier-sum decomposition over the half interval and the shifted holes. -/
lemma antipodal_fourierSum_swappedHoles_nat {H : Finset ℕ} (hH : H ⊆ range k)
    (t : ℕ) :
    fourierSum (swappedHoles k H) (t : ZMod (2 * k))
      = (∑ a ∈ range k, zeta k ^ (t * a))
        - (∑ h ∈ H, zeta k ^ (t * h))
        + (∑ h ∈ H, zeta k ^ (t * (h + k))) := by
  classical
  have hC := holeCast_subset_halfInterval (k := k) hH
  have hdisj0 : Disjoint (halfInterval k \ holeCast k H) (holeShift k H) :=
    (disjoint_halfInterval_holeShift (k := k) hH).mono_left (Finset.sdiff_subset)
  have hsum_union :
      (∑ x ∈ swappedHoles k H, ZMod.stdAddChar (x * (t : ZMod (2 * k))))
        = (∑ x ∈ halfInterval k \ holeCast k H,
              ZMod.stdAddChar (x * (t : ZMod (2 * k))))
          + (∑ x ∈ holeShift k H, ZMod.stdAddChar (x * (t : ZMod (2 * k)))) := by
    rw [swappedHoles, Finset.sum_union hdisj0]
  have hsdiff :
      (∑ x ∈ halfInterval k \ holeCast k H,
          ZMod.stdAddChar (x * (t : ZMod (2 * k))))
        = (∑ x ∈ halfInterval k, ZMod.stdAddChar (x * (t : ZMod (2 * k))))
          - (∑ x ∈ holeCast k H, ZMod.stdAddChar (x * (t : ZMod (2 * k)))) :=
    Finset.sum_sdiff_eq_sub hC
  rw [fourierSum, hsum_union, hsdiff, antipodal_sum_halfInterval]
  have hhalf :
      (∑ a ∈ range k, ZMod.stdAddChar ((a : ZMod (2 * k)) * (t : ZMod (2 * k))))
        = ∑ a ∈ range k, zeta k ^ (t * a) := by
    apply Finset.sum_congr rfl
    intro a ha
    have hm : a * t = t * a := Nat.mul_comm a t
    rw [← Nat.cast_mul, hm]
    exact antipodal_stdAddChar_natCast k (t * a)
  have hcast :
      (∑ x ∈ holeCast k H, ZMod.stdAddChar (x * (t : ZMod (2 * k))))
        = ∑ h ∈ H, zeta k ^ (t * h) := by
    rw [antipodal_sum_holeCast hH]
    apply Finset.sum_congr rfl
    intro h hh
    have hm : h * t = t * h := Nat.mul_comm h t
    rw [← Nat.cast_mul, hm]
    exact antipodal_stdAddChar_natCast k (t * h)
  have hsh :
      (∑ x ∈ holeShift k H, ZMod.stdAddChar (x * (t : ZMod (2 * k))))
        = ∑ h ∈ H, zeta k ^ (t * (h + k)) := by
    rw [antipodal_sum_holeShift hH]
    apply Finset.sum_congr rfl
    intro h hh
    rw [← Nat.cast_add]
    have hm : (h + k) * t = t * (h + k) := Nat.mul_comm (h + k) t
    rw [← Nat.cast_mul, hm]
    exact antipodal_stdAddChar_natCast k (t * (h + k))
  rw [hhalf, hcast, hsh]

/-- Geometric-sum form of the Fourier coefficient of `swappedHoles k H`. -/
lemma antipodal_fourierSum_swappedHoles_eq_geom {H : Finset ℕ}
    (hH : H ⊆ range k) {t : ℕ} (ht0 : 0 < t) (ht2 : t < 2 * k) :
    fourierSum (swappedHoles k H) (t : ZMod (2 * k))
      = (1 - (-1) ^ t) / (1 - zeta k ^ t)
        + ((-1) ^ t - 1) * ∑ h ∈ H, zeta k ^ (t * h) := by
  rw [antipodal_fourierSum_swappedHoles_nat hH t,
    sum_range_zeta_pow (halfInterval_pos) ht0 ht2]
  have hsum_shift : (∑ h ∈ H, zeta k ^ (t * (h + k)))
      = (-1) ^ t * ∑ h ∈ H, zeta k ^ (t * h) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    rw [show t * (h + k) = t * h + t * k by ring, pow_add,
      antipodal_zeta_pow_t_mul_k k t (by omega)]
    ring
  rw [hsum_shift]
  ring


lemma antipodal_two_div_one_sub_exp (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    (2 : ℂ) / (1 - Complex.exp (2 * (θ : ℂ) * Complex.I))
      = Complex.exp (-(θ : ℂ) * Complex.I) * (Complex.I / (Real.sin θ : ℂ)) := by
  let z : ℂ := (θ : ℂ) * Complex.I
  have hexpne : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hsin
  have h1 : 1 - Complex.exp (2 * (θ : ℂ) * Complex.I)
      = - Complex.exp z * (Complex.exp z - Complex.exp (-z)) := by
    have h2 : Complex.exp (2 * (θ : ℂ) * Complex.I) =
        Complex.exp z * Complex.exp z := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [z]
      ring
    have h3 : Complex.exp z * Complex.exp (-z) = 1 := by
      rw [← Complex.exp_add]
      simp
    rw [h2, show (1 : ℂ) - Complex.exp z * Complex.exp z =
      -(Complex.exp z * (Complex.exp z - Complex.exp (-z))) by
        rw [mul_sub, h3]; ring]
    ring
  have h4 : Complex.exp z - Complex.exp (-z) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
    have hneg : -z = ((-θ : ℝ) : ℂ) * Complex.I := by
      dsimp [z]
      push_cast
      ring
    rw [show z = ((θ : ℝ) : ℂ) * Complex.I by rfl, hneg,
      Complex.exp_ofReal_mul_I θ, Complex.exp_ofReal_mul_I (-θ)]
    rw [Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [h1, h4]
  have hnegz : Complex.exp (-z) = (Complex.exp z)⁻¹ := Complex.exp_neg z
  have hnegtheta : Complex.exp (-(θ : ℂ) * Complex.I) = (Complex.exp z)⁻¹ := by
    rw [show -(θ : ℂ) * Complex.I = -z by dsimp [z]; ring, hnegz]
  rw [hnegtheta]
  field_simp [hexpne, hsinC, Complex.I_ne_zero]
  ring_nf
  rw [sq, Complex.I_mul_I]

/-! ## Exact Fourier spectrum of `A_H` -/

/-- Nonzero even frequencies have zero Fourier coefficient. -/
lemma antipodal_fourierSum_swappedHoles_even {H : Finset ℕ} (hH : H ⊆ range k)
    {t : ℕ} (ht0 : 0 < t) (ht2 : t < 2 * k) (heven : Even t) :
    fourierSum (swappedHoles k H) (t : ZMod (2 * k)) = 0 := by
  rw [antipodal_fourierSum_swappedHoles_eq_geom hH ht0 ht2, heven.neg_one_pow]
  ring

/-- The complex exponential formula for odd frequencies. -/
lemma antipodal_fourierSum_swappedHoles_odd {H : Finset ℕ} (hH : H ⊆ range k)
    {t : ℕ} (ht0 : 0 < t) (ht2 : t < 2 * k) (hodd : Odd t) :
    fourierSum (swappedHoles k H) (t : ZMod (2 * k))
      = Complex.exp (-(antipodal_angle k t : ℂ) * Complex.I) *
          ((Complex.I / (Real.sin (antipodal_angle k t) : ℂ))
            - 2 * ∑ h ∈ H,
                Complex.exp ((2 * (h : ℂ) + 1) *
                  (antipodal_angle k t : ℂ) * Complex.I)) := by
  have hk : 0 < k := halfInterval_pos
  rw [antipodal_fourierSum_swappedHoles_eq_geom hH ht0 ht2, hodd.neg_one_pow]
  have hcoef1 : (1 : ℂ) - -1 = 2 := by norm_num
  have hcoef2 : (-1 : ℂ) - 1 = -2 := by norm_num
  rw [hcoef1, hcoef2]
  have hfirst :
      (2 : ℂ) / (1 - zeta k ^ t)
        = Complex.exp (-(antipodal_angle k t : ℂ) * Complex.I) *
            (Complex.I / (Real.sin (antipodal_angle k t) : ℂ)) := by
    rw [antipodal_zeta_pow_eq_exp_angle k t hk]
    exact antipodal_two_div_one_sub_exp _
      (antipodal_sin_angle_ne_zero ht0 ht2)
  have hsum :
      (∑ h ∈ H, zeta k ^ (t * h))
        = Complex.exp (-(antipodal_angle k t : ℂ) * Complex.I) *
            ∑ h ∈ H, Complex.exp ((2 * (h : ℂ) + 1) *
              (antipodal_angle k t : ℂ) * Complex.I) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    rw [antipodal_zeta_pow_eq_exp_angle k (t * h) hk]
    rw [← Complex.exp_add]
    congr 1
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hangle :
        2 * (antipodal_angle k (t * h) : ℂ) =
          -(antipodal_angle k t : ℂ) +
            (2 * (h : ℂ) + 1) * (antipodal_angle k t : ℂ) := by
      dsimp [antipodal_angle]
      push_cast
      field_simp
      ring
    calc
      2 * (antipodal_angle k (t * h) : ℂ) * Complex.I
          = (2 * (antipodal_angle k (t * h) : ℂ)) * Complex.I := by ring
      _ = (-(antipodal_angle k t : ℂ) +
            (2 * (h : ℂ) + 1) * (antipodal_angle k t : ℂ)) * Complex.I := by
            rw [hangle]
      _ = (-(antipodal_angle k t : ℂ) * Complex.I) +
            (2 * (h : ℂ) + 1) *
              (antipodal_angle k t : ℂ) * Complex.I := by ring
  rw [hfirst, hsum]
  have hsin_eq : (Real.sin (antipodal_angle k t) : ℂ) =
      Complex.sin (antipodal_angle k t : ℂ) := by
    rw [Complex.ofReal_sin]
  rw [hsin_eq]
  ring


/-- Modulus of the odd-frequency exponential formula, after removing the unit
factor `exp(-i θ)`. -/
lemma antipodal_fourierSum_swappedHoles_odd_norm {H : Finset ℕ}
    (hH : H ⊆ range k) {t : ℕ} (ht0 : 0 < t) (ht2 : t < 2 * k) (hodd : Odd t) :
    ‖fourierSum (swappedHoles k H) (t : ZMod (2 * k))‖
      = ‖Complex.I / (Real.sin (antipodal_angle k t) : ℂ)
          - 2 * ∑ h ∈ H, Complex.exp ((2 * (h : ℂ) + 1) *
              (antipodal_angle k t : ℂ) * Complex.I)‖ := by
  rw [antipodal_fourierSum_swappedHoles_odd hH ht0 ht2 hodd]
  have hexpnorm :
      ‖Complex.exp (-(antipodal_angle k t : ℂ) * Complex.I)‖ = 1 := by
    have harg : -(antipodal_angle k t : ℂ) * Complex.I =
        ((-antipodal_angle k t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hexpnorm, one_mul]

/-- Sharp two-sided modulus bounds for the odd-frequency Fourier coefficient
of an antipodal hole set of size `r`. -/
lemma antipodal_fourierSum_swappedHoles_odd_bounds {H : Finset ℕ}
    (hH : H ⊆ range k) {t : ℕ} (ht0 : 0 < t) (ht2 : t < 2 * k) (hodd : Odd t) :
    (1 / |Real.sin (antipodal_angle k t)| - 2 * (H.card : ℝ)
        ≤ ‖fourierSum (swappedHoles k H) (t : ZMod (2 * k))‖) ∧
      (‖fourierSum (swappedHoles k H) (t : ZMod (2 * k))‖
        ≤ 1 / |Real.sin (antipodal_angle k t)| + 2 * (H.card : ℝ)) := by
  let θ : ℝ := antipodal_angle k t
  let S : ℂ := ∑ h ∈ H, Complex.exp ((2 * (h : ℂ) + 1) *
    (antipodal_angle k t : ℂ) * Complex.I)
  let A : ℂ := Complex.I / (Real.sin θ : ℂ)
  have hnorm := antipodal_fourierSum_swappedHoles_odd_norm hH ht0 ht2 hodd
  change ‖fourierSum (swappedHoles k H) (t : ZMod (2 * k))‖ = ‖A - 2 * S‖ at hnorm
  have hA : ‖A‖ = 1 / |Real.sin θ| := by
    dsimp [A]
    rw [norm_div, norm_I, norm_real, Real.norm_eq_abs, one_div]
  have hS : ‖S‖ ≤ (H.card : ℝ) := by
    dsimp [S]
    calc
      ‖∑ h ∈ H, Complex.exp ((2 * (h : ℂ) + 1) *
          (antipodal_angle k t : ℂ) * Complex.I)‖
          ≤ ∑ h ∈ H, ‖Complex.exp ((2 * (h : ℂ) + 1) *
              (antipodal_angle k t : ℂ) * Complex.I)‖ :=
            norm_sum_le _ _
      _ = ∑ h ∈ H, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro h hh
            have harg : ((2 * (h : ℂ) + 1) * (antipodal_angle k t : ℂ) * Complex.I)
                = ((((2 * (h : ℝ) + 1) * antipodal_angle k t : ℝ)) : ℂ) * Complex.I := by
              push_cast
              ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
      _ = (H.card : ℝ) := by simp
  have h2S : ‖2 * S‖ ≤ 2 * (H.card : ℝ) := by
    rw [norm_mul]
    norm_num
    linarith
  constructor
  · rw [hnorm]
    have hlow := norm_sub_norm_le A (2 * S)
    have : ‖A‖ - 2 * (H.card : ℝ) ≤ ‖A‖ - ‖2 * S‖ := by linarith
    linarith
  · rw [hnorm]
    have hup := norm_sub_le A (2 * S)
    linarith



/-! ## Unit frequencies and the csc-gap consequence -/

lemma antipodal_unit_val_pos (v : (ZMod (2 * k))ˣ) :
    0 < (v : ZMod (2 * k)).val := by
  by_contra h
  have h0 : (v : ZMod (2 * k)).val = 0 := by omega
  have hz : (v : ZMod (2 * k)) = 0 := by
    rw [← ZMod.natCast_zmod_val (v : ZMod (2 * k)), h0]
    simp
  have hinv : ((v⁻¹ : (ZMod (2 * k))ˣ) : ZMod (2 * k)) * (v : ZMod (2 * k)) = 1 := by
    simpa using congrArg (fun u : (ZMod (2 * k))ˣ => (u : ZMod (2 * k))) v.inv_mul
  rw [hz, mul_zero] at hinv
  haveI : Fact (1 < 2 * k) := ⟨by have hk := halfInterval_pos (k := k); omega⟩
  have hval := congrArg ZMod.val hinv
  rw [ZMod.val_zero, ZMod.val_one] at hval
  exact zero_ne_one hval

lemma antipodal_unit_val_odd (v : (ZMod (2 * k))ˣ) :
    Odd (v : ZMod (2 * k)).val := by
  have hunit : IsUnit (((v : ZMod (2 * k)).val : ℕ) : ZMod (2 * k)) := by
    rw [ZMod.natCast_zmod_val]
    exact Units.isUnit v
  have hcop : Nat.Coprime (v : ZMod (2 * k)).val (2 * k) :=
    (ZMod.isUnit_iff_coprime (v : ZMod (2 * k)).val (2 * k)).mp hunit
  rcases Nat.even_or_odd (v : ZMod (2 * k)).val with he | ho
  · exfalso
    rcases he with ⟨q, hq⟩
    have h2val : 2 ∣ (v : ZMod (2 * k)).val := ⟨q, by omega⟩
    have h2n : 2 ∣ 2 * k := ⟨k, by ring⟩
    have h2g : 2 ∣ Nat.gcd (v : ZMod (2 * k)).val (2 * k) := Nat.dvd_gcd h2val h2n
    rw [hcop.gcd_eq_one] at h2g
    norm_num at h2g
  · exact ho

lemma antipodal_unit_val_ne_one (v : (ZMod (2 * k))ˣ) (hv1 : v ≠ 1) :
    (v : ZMod (2 * k)).val ≠ 1 := by
  intro h
  apply hv1
  apply Units.ext
  rw [← ZMod.natCast_zmod_val (v : ZMod (2 * k)), h]
  norm_num

lemma antipodal_unit_val_ne_last (v : (ZMod (2 * k))ˣ) (hvm1 : v ≠ -1) :
    (v : ZMod (2 * k)).val ≠ 2 * k - 1 := by
  intro h
  apply hvm1
  have hk : 0 < k := halfInterval_pos
  have hneg : (((2 * k - 1 : ℕ) : ℕ) : ZMod (2 * k)) = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    have hsum : (2 * k - 1) + 1 = 2 * k := by omega
    calc
      ((2 * k - 1 : ℕ) : ZMod (2 * k)) + 1
          = ((2 * k - 1 : ℕ) : ZMod (2 * k)) + ((1 : ℕ) : ZMod (2 * k)) := by norm_num
      _ = (((2 * k - 1) + 1 : ℕ) : ZMod (2 * k)) := by rw [Nat.cast_add]
      _ = ((2 * k : ℕ) : ZMod (2 * k)) := by rw [hsum]
      _ = 0 := ZMod.natCast_self (2 * k)
  apply Units.ext
  rw [← ZMod.natCast_zmod_val (v : ZMod (2 * k)), h]
  exact hneg

lemma antipodal_unit_val_bounds (v : (ZMod (2 * k))ˣ) (hv1 : v ≠ 1) (hvm1 : v ≠ -1) :
    3 ≤ (v : ZMod (2 * k)).val ∧ (v : ZMod (2 * k)).val ≤ 2 * k - 3 := by
  have hpos := antipodal_unit_val_pos v
  have hodd := antipodal_unit_val_odd v
  have hne1 := antipodal_unit_val_ne_one v hv1
  have hnelast := antipodal_unit_val_ne_last v hvm1
  have hlt := ZMod.val_lt (v : ZMod (2 * k))
  rcases hodd with ⟨q, hq⟩
  omega

lemma antipodal_unit_freqDist_bounds (v : (ZMod (2 * k))ˣ) (hv1 : v ≠ 1) (hvm1 : v ≠ -1) :
    3 ≤ freqDist k (v : ZMod (2 * k)).val ∧
      freqDist k (v : ZMod (2 * k)).val ≤ k := by
  obtain ⟨h3, hlast⟩ := antipodal_unit_val_bounds v hv1 hvm1
  dsimp [freqDist]
  constructor <;> omega

lemma antipodal_csc_sub_csc_three_mul {x : ℝ} (hx : Real.sin x ≠ 0)
    (h3x : Real.sin (3 * x) ≠ 0) :
    1 / Real.sin x - 1 / Real.sin (3 * x) =
      2 * Real.cos (2 * x) / Real.sin (3 * x) := by
  have hcos := Real.sin_sq_add_cos_sq x
  field_simp [hx, h3x]
  rw [Real.sin_three_mul, show x * 2 = 2 * x by ring, Real.cos_two_mul']
  linear_combination -2 * Real.sin x * hcos

lemma antipodal_k_ge_10_of_gap (hgap :
    4 < 1 / Real.sin (theta k) - 1 / Real.sin (3 * theta k)) : 10 ≤ k := by
  have hk0 : 0 < k := halfInterval_pos
  by_contra hk10
  have hk9 : k ≤ 9 := by omega
  by_cases hk3 : 3 ≤ k
  · let x : ℝ := theta k
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
    have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hk9R : (k : ℝ) ≤ 9 := by exact_mod_cast hk9
    have hx0 : 0 < x := by dsimp [x, theta]; positivity
    have h3lower : Real.pi / 6 ≤ 3 * x := by
      dsimp [x, theta]
      rw [show (3 : ℝ) * (Real.pi / (2 * (k : ℝ))) =
        (3 * Real.pi) / (2 * (k : ℝ)) by ring]
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 6)
        (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
      nlinarith [Real.pi_pos]
    have h3upper : 3 * x ≤ Real.pi / 2 := by
      dsimp [x, theta]
      rw [show (3 : ℝ) * (Real.pi / (2 * (k : ℝ))) =
        (3 * Real.pi) / (2 * (k : ℝ)) by ring]
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))
        (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    have hxle : x ≤ Real.pi := by
      dsimp [x, theta]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
      nlinarith [Real.pi_pos, hk3R]
    have hsinx_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith)
    have hsin3_ge : (1 / 2 : ℝ) ≤ Real.sin (3 * x) := by
      have h := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 6)
        h3upper h3lower
      simpa [Real.sin_pi_div_six] using h
    have hsin3_pos : 0 < Real.sin (3 * x) := by linarith
    have hid := antipodal_csc_sub_csc_three_mul hsinx_pos.ne' hsin3_pos.ne'
    have hgap' : (4 : ℝ) < 2 * Real.cos (2 * x) / Real.sin (3 * x) := by
      rw [← hid]
      simpa [x] using hgap
    have hcosle : Real.cos (2 * x) ≤ 1 := Real.cos_le_one _
    have hupper : 2 * Real.cos (2 * x) / Real.sin (3 * x) ≤ 4 := by
      rw [div_le_iff₀ hsin3_pos]
      nlinarith [hcosle, hsin3_ge]
    linarith
  · have hk_lt : k < 3 := by omega
    interval_cases k
    · have h0 : Real.sin (theta 1) = 1 := by
        simp [theta, Real.sin_pi_div_two]
      have harg : 3 * theta 1 = Real.pi + Real.pi / 2 := by
        simp [theta]; ring
      have h1 : Real.sin (3 * theta 1) = -1 := by
        rw [harg, show Real.pi + Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_two]
      rw [h0, h1] at hgap
      norm_num at hgap
    · have h0 : Real.sin (theta 2) = Real.sqrt 2 / 2 := by
        dsimp [theta]
        norm_num
      have harg : 3 * theta 2 = Real.pi - Real.pi / 4 := by
        dsimp [theta]; ring
      have h1 : Real.sin (3 * theta 2) = Real.sqrt 2 / 2 := by
        rw [harg, Real.sin_pi_sub, Real.sin_pi_div_four]
      rw [h0, h1] at hgap
      have hzero : (1 : ℝ) / (Real.sqrt 2 / 2) - 1 / (Real.sqrt 2 / 2) = 0 :=
        sub_self _
      rw [hzero] at hgap
      norm_num at hgap

lemma antipodal_sin_freq_ge_sin_three {m : ℕ} (hk : 10 ≤ k)
    (hm3 : 3 ≤ m) (hmk : m ≤ k) :
    Real.sin (3 * theta k) ≤ Real.sin ((m : ℝ) * theta k) := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  let x : ℝ := theta k
  have hx0 : 0 < x := by dsimp [x, theta]; positivity
  have hxle : x ≤ Real.pi / 20 := by
    dsimp [x, theta]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))
      (by norm_num : (0 : ℝ) < 20)]
    have hk10R : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  have h3pos : 0 < 3 * x := by linarith
  have h3le_half : 3 * x ≤ Real.pi / 2 := by nlinarith [hxle, Real.pi_pos]
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have hmkR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
  have hmx_le_half : (m : ℝ) * x ≤ Real.pi / 2 := by
    have : (m : ℝ) * x ≤ (k : ℝ) * x :=
      mul_le_mul_of_nonneg_right hmkR hx0.le
    have hkx : (k : ℝ) * x = Real.pi / 2 := by
      dsimp [x, theta]
      field_simp [hkR.ne']
    linarith
  have h3le_m : 3 * x ≤ (m : ℝ) * x := by
    have h := mul_le_mul_of_nonneg_right hmR hx0.le
    simpa [mul_comm] using h
  have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by nlinarith [Real.pi_pos, hx0] : -(Real.pi / 2) ≤ 3 * x)
    hmx_le_half h3le_m
  simpa [x] using hmono



/-! **Uniform spectral separation for antipodal holes.**  The exact
odd-frequency formula gives
`|S_{A_H}(1)| - |S_{A_H}(v)| ≥ csc θ_1 - csc 3θ_1 - 4r` for every unit
`v ≠ ±1`.  If the cosecant gap exceeds `4r`, the right-hand side is
positive; moreover `S_{A_H}(1) ≠ 0`.  The corollaries give the explicit
conditions `k ≥ 10r` and `k ≥ 3πr+1`. -/

/-- Uniform spectral separation for arbitrary antipodal hole sets `A_H` of
cardinality `r`, under the cosecant-gap hypothesis. -/
theorem antipodal_spectral_separation {r : ℕ} (hr : 1 ≤ r)
    (hgap : 4 * (r : ℝ) <
      1 / Real.sin (theta k) - 1 / Real.sin (3 * theta k))
    {H : Finset ℕ} (hH : H ⊆ range k) (hcard : H.card = r) :
    (∀ (v : (ZMod (2 * k))ˣ), v ≠ 1 → v ≠ -1 →
      ‖fourierSum (swappedHoles k H) (1 : ZMod (2 * k))‖ >
        ‖fourierSum (swappedHoles k H) (v : ZMod (2 * k))‖) ∧
    fourierSum (swappedHoles k H) (1 : ZMod (2 * k)) ≠ 0 := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hk10 : 10 ≤ k := by
    apply antipodal_k_ge_10_of_gap
    nlinarith
  have hk0 : 0 < k := by omega
  have hθ0 : 0 < theta k := by dsimp [theta]; positivity
  have hθle : theta k ≤ Real.pi / 20 := by
    dsimp [theta]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))
      (by norm_num : (0 : ℝ) < 20)]
    have hk10R : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
    nlinarith [Real.pi_pos]
  have hθltpi : theta k < Real.pi := by linarith [Real.pi_pos]
  have h3θpos : 0 < 3 * theta k := by linarith
  have h3θltpi : 3 * theta k < Real.pi := by nlinarith [Real.pi_pos]
  have hsinθ_pos : 0 < Real.sin (theta k) :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 hθltpi
  have hsin3_pos : 0 < Real.sin (3 * theta k) :=
    Real.sin_pos_of_pos_of_lt_pi h3θpos h3θltpi
  have hcardR : (H.card : ℝ) = (r : ℝ) := by exact_mod_cast hcard
  have hodd1 : Odd (1 : ℕ) := ⟨0, by norm_num⟩
  have h1bounds := antipodal_fourierSum_swappedHoles_odd_bounds hH
    (by norm_num : 0 < (1 : ℕ)) (by omega : 1 < 2 * k) hodd1
  have hlow : 1 / Real.sin (theta k) - 2 * (r : ℝ) ≤
      ‖fourierSum (swappedHoles k H) (1 : ZMod (2 * k))‖ := by
    have h := h1bounds.1
    rw [antipodal_angle_one, abs_of_pos hsinθ_pos, hcardR] at h
    simpa using h
  have hS1ne : fourierSum (swappedHoles k H) (1 : ZMod (2 * k)) ≠ 0 := by
    have hcsc3pos : 0 < 1 / Real.sin (3 * theta k) :=
      one_div_pos.mpr hsin3_pos
    have hpos : 0 < 1 / Real.sin (theta k) - 2 * (r : ℝ) := by
      linarith
    have hnorm : 0 < ‖fourierSum (swappedHoles k H) (1 : ZMod (2 * k))‖ :=
      lt_of_lt_of_le hpos hlow
    exact (norm_pos_iff.mp hnorm)
  constructor
  · intro v hv1 hvm1
    let t := (v : ZMod (2 * k)).val
    have ht0 : 0 < t := antipodal_unit_val_pos v
    have ht2 : t < 2 * k := ZMod.val_lt (v : ZMod (2 * k))
    have hoddv : Odd t := antipodal_unit_val_odd v
    have hvb := antipodal_fourierSum_swappedHoles_odd_bounds hH ht0 ht2 hoddv
    have hvval : ((t : ℕ) : ZMod (2 * k)) = (v : ZMod (2 * k)) :=
      ZMod.natCast_zmod_val (v : ZMod (2 * k))
    have hm_bounds := antipodal_unit_freqDist_bounds v hv1 hvm1
    have hsin_abs : |Real.sin (antipodal_angle k t)| =
        Real.sin ((freqDist k t : ℝ) * theta k) := by
      have h := abs_sin_eq_freqDist (k := k) (t := t) hk0 ht0 ht2
      dsimp [antipodal_angle, theta]
      rw [h]
      ring_nf
    have hsin_ge : Real.sin (3 * theta k) ≤
        |Real.sin (antipodal_angle k t)| := by
      rw [hsin_abs]
      exact antipodal_sin_freq_ge_sin_three hk10 hm_bounds.1 hm_bounds.2
    have hsin_abs_pos : 0 < |Real.sin (antipodal_angle k t)| :=
      lt_of_lt_of_le hsin3_pos hsin_ge
    have hinv_le : 1 / |Real.sin (antipodal_angle k t)| ≤
        1 / Real.sin (3 * theta k) :=
      (one_div_le_one_div hsin_abs_pos hsin3_pos).mpr hsin_ge
    have hupper :
        ‖fourierSum (swappedHoles k H) (v : ZMod (2 * k))‖ ≤
          1 / Real.sin (3 * theta k) + 2 * (r : ℝ) := by
      have h := hvb.2
      rw [hvval, hcardR] at h
      linarith
    have hgap' : 1 / Real.sin (3 * theta k) + 2 * (r : ℝ) <
        1 / Real.sin (theta k) - 2 * (r : ℝ) := by
      linarith
    exact lt_of_le_of_lt hupper (lt_of_lt_of_le hgap' hlow)
  · exact hS1ne

/-- The `k ≥ 10 r` corollary of uniform spectral separation. -/
theorem antipodal_spectral_separation_ten_mul {r : ℕ} (hr : 1 ≤ r)
    {H : Finset ℕ} (hH : H ⊆ range k) (hcard : H.card = r)
    (hk : 10 * r ≤ k) :
    (∀ (v : (ZMod (2 * k))ˣ), v ≠ 1 → v ≠ -1 →
      ‖fourierSum (swappedHoles k H) (1 : ZMod (2 * k))‖ >
        ‖fourierSum (swappedHoles k H) (v : ZMod (2 * k))‖) ∧
    fourierSum (swappedHoles k H) (1 : ZMod (2 * k)) ≠ 0 := by
  exact antipodal_spectral_separation hr
    (csc_gap_gt_four_mul r hr hk) hH hcard

/-- The `k ≥ 3πr + 1` corollary of uniform spectral separation. -/
theorem antipodal_spectral_separation_three_pi {r : ℕ} (hr : 1 ≤ r)
    {H : Finset ℕ} (hH : H ⊆ range k) (hcard : H.card = r)
    (hk : 3 * Real.pi * (r : ℝ) + 1 ≤ (k : ℝ)) :
    (∀ (v : (ZMod (2 * k))ˣ), v ≠ 1 → v ≠ -1 →
      ‖fourierSum (swappedHoles k H) (1 : ZMod (2 * k))‖ >
        ‖fourierSum (swappedHoles k H) (v : ZMod (2 * k))‖) ∧
    fourierSum (swappedHoles k H) (1 : ZMod (2 * k)) ≠ 0 := by
  exact antipodal_spectral_separation hr
    (csc_gap_gt_four_mul_of_three_pi r hr hk) hH hcard



/-! ## Sumset consequences for antipodal hole sets -/

/-- Missing elements in `A + v·comp A` correspond to affine stabilizers of
`A_H`; this is the pointwise form used below. -/
lemma antipodal_missing_dilatedCompl_iff {A : Finset (ZMod (2 * k))}
    (v : (ZMod (2 * k))ˣ) (u : ZMod (2 * k)) :
    u ∉ sumset A (dilatedCompl A v) ↔
      A.image (fun a => u - (v : ZMod (2 * k)) * a) = A := by
  have h := missing_iff_affine_stabilizer A (univ \ A) rfl
    (ZModInstantiation.mulUnitAddEquiv v) u
  simpa [dilatedCompl, ZModInstantiation.mulUnitAddEquiv,
    Finset.compl_eq_univ_sdiff] using h

/-- A strict separation of the first Fourier coefficient from the `v`-th
frequency makes the Fourier modulus defect at `v` positive. -/
lemma antipodal_modulusDefect_pos_of_separation {A : Finset (ZMod (2 * k))}
    (v : (ZMod (2 * k))ˣ)
    (hsep : ‖fourierSum A (1 : ZMod (2 * k))‖ >
      ‖fourierSum A (v : ZMod (2 * k))‖) :
    0 < modulusDefect A v := by
  classical
  haveI : Fact (1 < 2 * k) := ⟨by have hk := halfInterval_pos (k := k); omega⟩
  have hmem : (1 : ZMod (2 * k)) ∈ (univ : Finset (ZMod (2 * k))).erase 0 := by
    simp
  have hnonneg : ∀ ξ ∈ (univ : Finset (ZMod (2 * k))).erase 0,
      0 ≤ (‖fourierSum A ξ‖ - ‖fourierSum A ((v : ZMod (2 * k)) * ξ)‖) ^ 2 :=
    fun _ _ => sq_nonneg _
  have hterm : 0 < (‖fourierSum A (1 : ZMod (2 * k))‖ -
      ‖fourierSum A ((v : ZMod (2 * k)) * 1)‖) ^ 2 := by
    rw [mul_one]
    exact pow_pos (sub_pos.mpr hsep) 2
  have hle := Finset.single_le_sum hnonneg hmem
  exact lt_of_lt_of_le hterm hle

/-- For `v ≠ ±1`, spectral separation forces the sumset to be the whole
group. -/
lemma antipodal_sumset_eq_univ_of_separation {H : Finset ℕ}
    (hH : H ⊆ range k)
    (v : (ZMod (2 * k))ˣ) (_hv1 : v ≠ 1) (_hvm1 : v ≠ -1)
    (hsep : ‖fourierSum (swappedHoles k H) (1 : ZMod (2 * k))‖ >
      ‖fourierSum (swappedHoles k H) (v : ZMod (2 * k))‖) :
    sumset (swappedHoles k H) (dilatedCompl (swappedHoles k H) v) = univ := by
  have hcard : (swappedHoles k H).card = k := card_swappedHoles hH
  have hdef := antipodal_modulusDefect_pos_of_separation v hsep
  exact sumset_dilatedCompl_eq_univ_of_modulusDefect_pos (swappedHoles k H) v
    (by rw [hcard]) hdef

/-! For `v = -1`, nonvanishing of the first Fourier coefficient forces
`A_H - comp A_H = univ \ {0}`.  In particular the `v = -1` branch never
gives the full group; `0` is always missing. -/

/-- For `v = -1`, the nonvanishing of the first Fourier coefficient gives
`A_H - comp A_H = Z_{2k} \ {0}`. -/
lemma antipodal_sumset_neg_one_eq_univ_sdiff_zero
    {A : Finset (ZMod (2 * k))}
    (hS1 : fourierSum A (1 : ZMod (2 * k)) ≠ 0) :
    sumset A (dilatedCompl A (-1 : (ZMod (2 * k))ˣ)) = univ \ {0} := by
  classical
  have hmiss : ∀ u : ZMod (2 * k),
      u ∉ sumset A (dilatedCompl A (-1 : (ZMod (2 * k))ˣ)) ↔
        A.image (fun a => u + a) = A := by
    intro u
    have h := antipodal_missing_dilatedCompl_iff (A := A)
      (-1 : (ZMod (2 * k))ˣ) u
    have hfun : (fun a : ZMod (2 * k) =>
        u - ((-1 : (ZMod (2 * k))ˣ) : ZMod (2 * k)) * a)
        = fun a => u + a := by
      funext a
      have hv : ((-1 : (ZMod (2 * k))ˣ) : ZMod (2 * k)) = -1 := by simp
      rw [hv]
      ring
    simpa [hfun] using h
  have hfix0 : A.image (fun a : ZMod (2 * k) => (0 : ZMod (2 * k)) + a) = A := by
    simp
  have h0miss : (0 : ZMod (2 * k)) ∉
      sumset A (dilatedCompl A (-1 : (ZMod (2 * k))ˣ)) :=
    (hmiss 0).mpr hfix0
  have hiff_zero : ∀ u : ZMod (2 * k),
      u ∉ sumset A (dilatedCompl A (-1 : (ZMod (2 * k))ˣ)) ↔ u = 0 := by
    intro u
    constructor
    · intro hmissu
      have hfix := (hmiss u).mp hmissu
      have hfix' : A.image (fun x : ZMod (2 * k) => x + u) = A := by
        have hfun : (fun x : ZMod (2 * k) => x + u) = fun x => u + x := by
          funext x
          exact add_comm x u
        rw [hfun]
        exact hfix
      have hF := repair_fourierSum_affine A (1 : (ZMod (2 * k))ˣ) u
        (1 : ZMod (2 * k))
      simp only [Units.val_one, one_mul] at hF
      rw [hfix'] at hF
      have hF' : fourierSum A (1 : ZMod (2 * k)) =
          ZMod.stdAddChar u * fourierSum A (1 : ZMod (2 * k)) := by
        simpa using hF
      have hchar : ZMod.stdAddChar u = 1 := by
        apply mul_right_cancel₀ hS1
        rw [one_mul]
        exact hF'.symm
      apply ZMod.injective_stdAddChar
      simpa using hchar
    · intro hu
      subst u
      exact h0miss
  ext u
  simp only [mem_sdiff, mem_singleton, mem_univ, true_and]
  constructor
  · intro hmem hu
    subst u
    exact h0miss hmem
  · intro hu
    by_contra hmem
    exact hu ((hiff_zero u).mp hmem)

/-- For `v = +1`, the missing elements of `A + comp A` are exactly the axes
`u` of reflections `x ↦ u - x` stabilizing `A`. -/
lemma antipodal_missing_one_iff_reflection {A : Finset (ZMod (2 * k))}
    (u : ZMod (2 * k)) :
    u ∉ sumset A (dilatedCompl A (1 : (ZMod (2 * k))ˣ)) ↔
      A.image (fun a => u - a) = A := by
  have h := antipodal_missing_dilatedCompl_iff (A := A) (1 : (ZMod (2 * k))ˣ) u
  simpa [Units.val_one, one_mul] using h

/-! ## Exact reflection-symmetry criterion (Lemma `lem:reflection-AH`) -/

lemma antipodal_reflect_nat_eq {k a x η ε : ℕ} (hx : x < k)
    (hη : η = 0 ∨ η = 1) (hε : ε = 0 ∨ ε = 1) :
    let y := if x ≤ a then a - x else a + k - x
    let δ := (η + ε + (if a < x then 1 else 0)) % 2
    (a + η * k : ZMod (2 * k)) - (x + ε * k : ZMod (2 * k)) =
      ((y + k * δ : ℕ) : ZMod (2 * k)) := by
  intro y δ
  rcases hη with rfl | rfl <;> rcases hε with rfl | rfl <;>
    by_cases hxa : x ≤ a
  all_goals
    have hborrow : (if a < x then 1 else 0) = if x ≤ a then 0 else 1 := by
      split_ifs <;> omega
    dsimp [y, δ]
    rw [hborrow]
    simp only [hxa, if_true, if_false]
    norm_num
    rw [sub_eq_iff_eq_add]
    repeat rw [← Nat.cast_add]
    rw [ZMod.natCast_eq_natCast_iff]
    rw [Nat.modEq_iff_dvd]
    push_cast
    first
    | (use 0; omega)
    | (use 1; omega)

/-- The reflected residue `a - x mod k` in `{0,...,k-1}`. -/
def antipodal_reflectIndex (k a x : ℕ) : ℕ :=
  if x ≤ a then a - x else a + k - x

/-- The exact parity condition of Lemma `lem:reflection-AH`. -/
def antipodal_reflectCondition (k : ℕ) (H : Finset ℕ) (a η : ℕ) : Prop :=
  ∀ x < k,
    ((if antipodal_reflectIndex k a x ∈ H then 1 else 0) % 2) =
      ((if x ∈ H then 1 else 0) + η + (if a < x then 1 else 0)) % 2

lemma antipodal_reflectIndex_lt {k a x : ℕ} (ha : a < k) (hx : x < k) :
    antipodal_reflectIndex k a x < k := by
  dsimp [antipodal_reflectIndex]
  split_ifs <;> omega

lemma antipodal_mem_rep_iff {H : Finset ℕ} (hH : H ⊆ range k)
    {y δ : ℕ} (hy : y < k) (hδ : δ = 0 ∨ δ = 1) :
    ((y + k * δ : ℕ) : ZMod (2 * k)) ∈ swappedHoles k H ↔
      δ = (if y ∈ H then 1 else 0) := by
  have hy2 : y < 2 * k := by omega
  rcases hδ with rfl | rfl
  · have hval : y + k * 0 = y := by omega
    rw [hval, repair_mem_swappedHoles_nat hH hy2]
    by_cases hyH : y ∈ H
    · simp [hyH, hy, show ¬ k ≤ y by omega]
    · simp [hyH, hy, show ¬ k ≤ y by omega]
  · have hval : y + k * 1 = y + k := by omega
    have hval2 : y + k < 2 * k := by omega
    rw [hval, repair_mem_swappedHoles_nat hH hval2]
    by_cases hyH : y ∈ H
    · simp [hyH, show k ≤ y + k by omega, show y + k - k = y by omega]
    · simp [hyH, show k ≤ y + k by omega, show y + k - k = y by omega]

/-! **Exact reflection criterion.**  Write the reflection axis as
`λ = a + ηk` with `0 ≤ a < k` and `η ∈ {0,1}`.  The reflection preserves
`A_H` iff for every `x < k` the hole indicator at the reflected index
`a - x mod k` equals the indicator at `x`, plus `η`, plus the carry
`1_{a < x}`, modulo `2`. -/

/-- Lemma `lem:reflection-AH`: the reflection `x ↦ (a + ηk) - x` stabilizes
`A_H` iff the parity condition holds for every `x < k`. -/
lemma antipodal_reflection_stabilizes_iff {H : Finset ℕ} (hH : H ⊆ range k)
    {a η : ℕ} (ha : a < k) (hη : η = 0 ∨ η = 1) :
    (swappedHoles k H).image
        (fun X : ZMod (2 * k) => ((a + η * k : ℕ) : ZMod (2 * k)) - X)
      = swappedHoles k H ↔
    antipodal_reflectCondition k H a η := by
  classical
  let ε : ℕ → ℕ := fun x => if x ∈ H then 1 else 0
  let rep : ℕ → ZMod (2 * k) := fun x => ((x + k * ε x : ℕ) : ZMod (2 * k))
  let lam : ZMod (2 * k) := ((a + η * k : ℕ) : ZMod (2 * k))
  let R : ZMod (2 * k) → ZMod (2 * k) := fun X => lam - X
  have hε01 : ∀ x, ε x = 0 ∨ ε x = 1 := by
    intro x; dsimp [ε]; split_ifs <;> simp
  have hrep_mem : ∀ x < k, rep x ∈ swappedHoles k H := by
    intro x hx
    dsimp [rep]
    rw [antipodal_mem_rep_iff hH hx (hε01 x)]
  have hrep_inj : Set.InjOn rep (↑(range k) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : x < k := mem_range.mp hx
    have hy' : y < k := mem_range.mp hy
    have hxk : x + k * ε x < 2 * k := by
      have := hε01 x; rcases this with h | h <;> rw [h] <;> omega
    have hyk : y + k * ε y < 2 * k := by
      have := hε01 y; rcases this with h | h <;> rw [h] <;> omega
    have hval := congrArg ZMod.val hxy
    rw [ZMod.val_natCast_of_lt hxk, ZMod.val_natCast_of_lt hyk] at hval
    have h1 := hε01 x
    have h2 := hε01 y
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hval <;> omega
  have hreps_eq : (range k).image rep = swappedHoles k H := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hrep_mem x (mem_range.mp hx)
    · rw [Finset.card_image_of_injOn hrep_inj, card_range, card_swappedHoles hH]
  have hRval : ∀ x < k,
      R (rep x) = ((antipodal_reflectIndex k a x +
        k * ((η + ε x + (if a < x then 1 else 0)) % 2) : ℕ) : ZMod (2 * k)) := by
    intro x hx
    have hnat := antipodal_reflect_nat_eq (k := k) (a := a) (x := x)
      (η := η) (ε := ε x) hx hη (hε01 x)
    simpa [R, rep, lam, antipodal_reflectIndex, ε] using hnat
  have hδlt : ∀ x, ((η + ε x + (if a < x then 1 else 0)) % 2) = 0 ∨
      ((η + ε x + (if a < x then 1 else 0)) % 2) = 1 := by
    intro x
    have := Nat.mod_lt (η + ε x + (if a < x then 1 else 0)) (by norm_num : 0 < 2)
    omega
  constructor
  · intro hfix x hx
    have hmemR : R (rep x) ∈ swappedHoles k H := by
      rw [← hfix]
      exact mem_image.mpr ⟨rep x, hrep_mem x hx, rfl⟩
    rw [hRval x hx] at hmemR
    have hy := antipodal_reflectIndex_lt ha hx
    have hiff := (antipodal_mem_rep_iff hH hy (hδlt x)).mp hmemR
    change ((if antipodal_reflectIndex k a x ∈ H then 1 else 0) % 2) =
      ((if x ∈ H then 1 else 0) + η + (if a < x then 1 else 0)) % 2
    have hind : ((if antipodal_reflectIndex k a x ∈ H then 1 else 0) % 2) =
        (if antipodal_reflectIndex k a x ∈ H then 1 else 0) := by
      split_ifs <;> omega
    rw [hind, ← hiff]
    congr 1
    dsimp [ε]
    omega
  · intro hcond
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [← hreps_eq] at hy
      rcases mem_image.mp hy with ⟨X, hX, rfl⟩
      rcases mem_image.mp hX with ⟨x, hx, rfl⟩
      have hx' := mem_range.mp hx
      change R (rep x) ∈ swappedHoles k H
      rw [hRval x hx']
      have hyidx := antipodal_reflectIndex_lt ha hx'
      apply (antipodal_mem_rep_iff hH hyidx (hδlt x)).mpr
      have hc := hcond x hx'
      have hind : ((if antipodal_reflectIndex k a x ∈ H then 1 else 0) % 2) =
          (if antipodal_reflectIndex k a x ∈ H then 1 else 0) := by
        split_ifs <;> omega
      rw [hind] at hc
      rw [hc]
      congr 1
      dsimp [ε]
      omega
    · have hinj : Set.InjOn R (↑(swappedHoles k H) : Set (ZMod (2 * k))) := by
        intro u hu v hv huv
        simp only [R] at huv
        exact sub_right_injective huv
      rw [Finset.card_image_of_injOn hinj]

/-! ## Spectral-separation corollaries for sumset properties -/

lemma antipodal_one_ne_neg_one_of_two_le {k : ℕ} [NeZero (2 * k)]
    (hk : 2 ≤ k) : (1 : (ZMod (2 * k))ˣ) ≠ -1 := by
  intro h
  have hval := congrArg (fun v : (ZMod (2 * k))ˣ => (v : ZMod (2 * k)).val) h
  haveI : Fact (1 < 2 * k) := ⟨by omega⟩
  rw [Units.val_one, Units.val_neg, Units.val_one, ZMod.val_one] at hval
  have hneg : ((-1 : ZMod (2 * k))).val = 2 * k - 1 := by
    have hN : Nat.succ (2 * k - 1) = 2 * k := by omega
    have h := ZMod.val_neg_one (2 * k - 1)
    rw [hN] at h
    exact h
  rw [hneg] at hval
  omega

lemma antipodal_one_ne_neg_one_of_ge_ten {k : ℕ} [NeZero (2 * k)]
    (hk : 10 ≤ k) : (1 : (ZMod (2 * k))ˣ) ≠ -1 := by
  exact antipodal_one_ne_neg_one_of_two_le (by omega)

theorem antipodal_sumset_neg_one_of_separation {r : ℕ} (hr : 1 ≤ r)
    (hgap : 4 * (r : ℝ) <
      1 / Real.sin (theta k) - 1 / Real.sin (3 * theta k))
    {H : Finset ℕ} (hH : H ⊆ range k) (hcard : H.card = r) :
    sumset (swappedHoles k H)
        (dilatedCompl (swappedHoles k H) (-1 : (ZMod (2 * k))ˣ)) =
      univ \ {0} := by
  exact antipodal_sumset_neg_one_eq_univ_sdiff_zero
    (antipodal_spectral_separation hr hgap hH hcard).2

theorem antipodal_sumset_ne_units_of_separation {r : ℕ} (hr : 1 ≤ r)
    (hgap : 4 * (r : ℝ) <
      1 / Real.sin (theta k) - 1 / Real.sin (3 * theta k))
    {H : Finset ℕ} (hH : H ⊆ range k) (hcard : H.card = r)
    (v : (ZMod (2 * k))ˣ) (hv1 : v ≠ 1) (hvm1 : v ≠ -1) :
    sumset (swappedHoles k H) (dilatedCompl (swappedHoles k H) v) = univ := by
  have hsep := (antipodal_spectral_separation hr hgap hH hcard).1 v hv1 hvm1
  exact antipodal_sumset_eq_univ_of_separation hH v hv1 hvm1 hsep

/-! **Sumset property iff no reflection exists.**  Under the cosecant gap
condition, the `v ≠ ±1` branches give the full group, the `v = -1` branch
gives the complement of `{0}`, and only the reflection multiplier `v = +1`
can obstruct the property. -/

/-- Corollary `cor:r-hole-SP`: under the spectral-separation hypothesis,
`A_H` has the sumset property iff no reflection stabilizes it. -/
theorem antipodal_isSumsetProperty_iff_no_reflection {r : ℕ} (hr : 1 ≤ r)
    (hgap : 4 * (r : ℝ) <
      1 / Real.sin (theta k) - 1 / Real.sin (3 * theta k))
    {H : Finset ℕ} (hH : H ⊆ range k) (hcard : H.card = r) :
    IsSumsetProperty (swappedHoles k H) ↔
      ∀ u : ZMod (2 * k),
        (swappedHoles k H).image (fun a => u - a) ≠ swappedHoles k H := by
  have hsepall := antipodal_spectral_separation hr hgap hH hcard
  have hsep := hsepall.1
  have hS1ne := hsepall.2
  have hneg := antipodal_sumset_neg_one_eq_univ_sdiff_zero hS1ne
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hk10 : 10 ≤ k := antipodal_k_ge_10_of_gap (by nlinarith)
  have h1nem1 := antipodal_one_ne_neg_one_of_ge_ten (k := k) hk10
  constructor
  · intro hSP u hrefl
    have hmiss := (antipodal_missing_one_iff_reflection u).mpr hrefl
    have hSP' := hSP (1 : (ZMod (2 * k))ˣ) u
    simp only [ZModInstantiation.mulUnitAddEquiv] at hSP'
    have := hSP'.mp hmiss
    exact h1nem1 this.1
  · intro hnorefl v u
    constructor
    · intro hmiss
      by_cases hv1 : v = 1
      · subst v
        have hrefl := (antipodal_missing_one_iff_reflection u).mp hmiss
        exact False.elim (hnorefl u hrefl)
      · by_cases hvm1 : v = -1
        · subst v
          have hmiss' : u ∉ univ \ ({0} : Finset (ZMod (2 * k))) := by
            rw [← hneg]
            exact hmiss
          have hu0 : u = 0 := by
            by_contra hu
            exact hmiss' (by simp [hu])
          exact ⟨rfl, hu0⟩
        · have hsepv := hsep v hv1 hvm1
          have hsum := antipodal_sumset_eq_univ_of_separation hH v hv1 hvm1 hsepv
          have hmem : u ∈ sumset (swappedHoles k H)
              (dilatedCompl (swappedHoles k H) v) := by
            rw [hsum]
            exact mem_univ u
          exact False.elim (hmiss hmem)
    · rintro ⟨hv, hu⟩
      subst v
      subst u
      have hD : ((univ \ swappedHoles k H).image
          (ZModInstantiation.mulUnitAddEquiv (-1 : (ZMod (2 * k))ˣ))) =
          dilatedCompl (swappedHoles k H) (-1 : (ZMod (2 * k))ˣ) := by
        ext x
        simp [dilatedCompl, ZModInstantiation.mulUnitAddEquiv]
      rw [hD, hneg]
      simp

/-- The advertised `k ≥ 10r` version of Corollary `cor:r-hole-SP`. -/
theorem antipodal_isSumsetProperty_iff_no_reflection_ten_mul {r : ℕ} (hr : 1 ≤ r)
    {H : Finset ℕ} (hH : H ⊆ range k) (hcard : H.card = r)
    (hk : 10 * r ≤ k) :
    IsSumsetProperty (swappedHoles k H) ↔
      ∀ u : ZMod (2 * k),
        (swappedHoles k H).image (fun a => u - a) ≠ swappedHoles k H := by
  exact antipodal_isSumsetProperty_iff_no_reflection hr
    (csc_gap_gt_four_mul r hr hk) hH hcard

/-- The advertised `k ≥ 3πr + 1` version of Corollary `cor:r-hole-SP`. -/
theorem antipodal_isSumsetProperty_iff_no_reflection_three_pi {r : ℕ} (hr : 1 ≤ r)
    {H : Finset ℕ} (hH : H ⊆ range k) (hcard : H.card = r)
    (hk : 3 * Real.pi * (r : ℝ) + 1 ≤ (k : ℝ)) :
    IsSumsetProperty (swappedHoles k H) ↔
      ∀ u : ZMod (2 * k),
        (swappedHoles k H).image (fun a => u - a) ≠ swappedHoles k H := by
  exact antipodal_isSumsetProperty_iff_no_reflection hr
    (csc_gap_gt_four_mul_of_three_pi r hr hk) hH hcard



/-! ## Palindromic hole sets (Proposition `prop:palindromic`) -/

def antipodal_Hminus (k : ℕ) (H : Finset ℕ) : Finset ℕ :=
  H.filter fun h => 2 * h < k - 1

def antipodal_Hmid (k : ℕ) (H : Finset ℕ) : Finset ℕ :=
  H.filter fun h => 2 * h = k - 1

lemma antipodal_exp_pair {t h : ℕ} (hk : 0 < k) (htodd : Odd t)
    (hh : 2 * h < k - 1) :
    Complex.exp ((2 * (h : ℂ) + 1) * (antipodal_angle k t : ℂ) * Complex.I) +
      Complex.exp ((2 * ((k - 1 - h : ℕ) : ℂ) + 1) *
          (antipodal_angle k t : ℂ) * Complex.I)
      = 2 * Complex.I *
          (Real.sin ((2 * h + 1 : ℕ) * antipodal_angle k t) : ℂ) := by
  let θ : ℝ := antipodal_angle k t
  let x : ℝ := (2 * h + 1 : ℕ) * θ
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hhk : h ≤ k - 1 := by omega
  have hcast_sub : ((k - 1 - h : ℕ) : ℂ) = (k : ℂ) - 1 - (h : ℂ) := by
    have h1 : ((k - 1 - h : ℕ) : ℂ) = ((k - 1 : ℕ) : ℂ) - (h : ℂ) := by
      rw [Nat.cast_sub hhk]
    have h2 : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      push_cast
      ring
    rw [h1, h2]
  have hfst : (2 * (h : ℂ) + 1) * (θ : ℂ) * Complex.I = (x : ℂ) * Complex.I := by
    dsimp [x]
    push_cast
    ring
  have hsnd : (2 * ((k - 1 - h : ℕ) : ℂ) + 1) * (θ : ℂ) * Complex.I =
      (((t : ℝ) * Real.pi - x : ℝ) : ℂ) * Complex.I := by
    rw [hcast_sub]
    dsimp [x, θ, antipodal_angle]
    push_cast
    field_simp [hkC]
    ring
  rw [hfst, hsnd]
  have hsplit : (((t : ℝ) * Real.pi - x : ℝ) : ℂ) * Complex.I =
      (((t : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I + (((-x : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add]
  have htpi : Complex.exp ((((t : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
    have harg : (((t : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I =
        (t : ℂ) * ((Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I, htodd.neg_one_pow]
  have hnegx : Complex.exp (((-x : ℝ) : ℂ) * Complex.I) =
      (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I (-x)]
    rw [Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [htpi, hnegx]
  have hposx : Complex.exp ((x : ℂ) * Complex.I) =
      (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I x]
  rw [hposx]
  ring

lemma antipodal_exp_mid {t h : ℕ} (hk : 0 < k) (htodd : Odd t)
    (hh : 2 * h = k - 1) :
    Complex.exp ((2 * (h : ℂ) + 1) * (antipodal_angle k t : ℂ) * Complex.I)
      = Complex.I * ((-1 : ℂ) ^ ((t - 1) / 2)) := by
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rcases htodd with ⟨q, hq⟩
  have hq' : (t - 1) / 2 = q := by omega
  rw [hq']
  have hexp : (2 * (h : ℂ) + 1) * (antipodal_angle k t : ℂ) * Complex.I =
      ((q : ℂ) * (Real.pi * Complex.I)) +
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp [antipodal_angle]
    have hhC : 2 * (h : ℂ) + 1 = (k : ℂ) := by
      have hnat : 2 * h + 1 = k := by omega
      calc
        2 * (h : ℂ) + 1 = ((2 * h + 1 : ℕ) : ℂ) := by push_cast; ring
        _ = (k : ℂ) := by rw [hnat]
    rw [hhC]
    push_cast
    rw [hq]
    push_cast
    field_simp [hkC]
  rw [hexp, Complex.exp_add]
  have hqpi : Complex.exp ((q : ℂ) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ q := by
    rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hhalf : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    have harg : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I =
        ((Real.pi : ℂ) / 2) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  rw [hqpi, hhalf]
  ring

lemma antipodal_palindromic_Hplus_eq_image {H : Finset ℕ}
    (hH : H ⊆ range k) (hpal : H.image (fun h => k - 1 - h) = H) :
    H.filter (fun h => k - 1 < 2 * h) =
      (antipodal_Hminus k H).image (fun h => k - 1 - h) := by
  ext x
  simp only [antipodal_Hminus, mem_filter, mem_image]
  constructor
  · rintro ⟨hxH, hxgt⟩
    have hxle : x ≤ k - 1 := by
      have := mem_range.mp (hH hxH); omega
    refine ⟨k - 1 - x, ⟨?_, ?_⟩, ?_⟩
    · rw [← hpal]
      exact mem_image.mpr ⟨x, hxH, rfl⟩
    · omega
    · omega
  · rintro ⟨h, ⟨hhH, hhlt⟩, rfl⟩
    have hhle : h ≤ k - 1 := by
      have := mem_range.mp (hH hhH); omega
    constructor
    · rw [← hpal]
      exact mem_image.mpr ⟨h, hhH, rfl⟩
    · omega

lemma antipodal_palindromic_sum_exp {H : Finset ℕ}
    (hH : H ⊆ range k) (hpal : H.image (fun h => k - 1 - h) = H)
    {t : ℕ} (htodd : Odd t) :
    (∑ h ∈ H, Complex.exp ((2 * (h : ℂ) + 1) *
        (antipodal_angle k t : ℂ) * Complex.I))
      = 2 * Complex.I *
          (∑ h ∈ antipodal_Hminus k H,
            (Real.sin ((2 * h + 1 : ℕ) * antipodal_angle k t) : ℂ))
        + Complex.I * ((-1 : ℂ) ^ ((t - 1) / 2)) *
            ((antipodal_Hmid k H).card : ℂ) := by
  classical
  have hk : 0 < k := halfInterval_pos
  let f : ℕ → ℂ := fun h =>
    Complex.exp ((2 * (h : ℂ) + 1) * (antipodal_angle k t : ℂ) * Complex.I)
  let Hminus := antipodal_Hminus k H
  let Hmid := antipodal_Hmid k H
  let Hplus := H.filter fun h => k - 1 < 2 * h
  have hset : H = Hminus ∪ (Hmid ∪ Hplus) := by
    ext h
    simp only [Hminus, Hmid, Hplus, antipodal_Hminus, antipodal_Hmid,
      mem_union, mem_filter]
    constructor
    · intro hh
      by_cases hlt : 2 * h < k - 1
      · exact Or.inl ⟨hh, hlt⟩
      · by_cases heq : 2 * h = k - 1
        · exact Or.inr (Or.inl ⟨hh, heq⟩)
        · exact Or.inr (Or.inr ⟨hh, by omega⟩)
    · rintro (⟨hh, _⟩ | ⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
  have hdisj1 : Disjoint Hminus (Hmid ∪ Hplus) := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    simp only [Hminus, Hmid, Hplus, antipodal_Hminus, antipodal_Hmid,
      mem_union, mem_filter] at h1 h2
    omega
  have hdisj2 : Disjoint Hmid Hplus := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    simp only [Hmid, Hplus, antipodal_Hmid, mem_filter] at h1 h2
    omega
  have hplus_eq : Hplus = Hminus.image (fun h => k - 1 - h) := by
    simpa [Hminus, Hplus, antipodal_Hminus] using
      antipodal_palindromic_Hplus_eq_image (k := k) hH hpal
  have hplus_sum : (∑ h ∈ Hplus, f h) = ∑ h ∈ Hminus, f (k - 1 - h) := by
    rw [hplus_eq, Finset.sum_image]
    intro a ha b hb hab
    have ha' : a ∈ Hminus := ha
    have hb' : b ∈ Hminus := hb
    simp only [Hminus, antipodal_Hminus, mem_filter] at ha' hb'
    dsimp only at hab
    omega
  have hHsum : (∑ h ∈ H, f h)
      = (∑ h ∈ Hminus, f h) + (∑ h ∈ Hmid, f h) + (∑ h ∈ Hplus, f h) := by
    rw [hset, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    ring
  have hmid_sum : (∑ h ∈ Hmid, f h)
      = Complex.I * ((-1 : ℂ) ^ ((t - 1) / 2)) * (Hmid.card : ℂ) := by
    have hconst : ∀ h ∈ Hmid, f h = Complex.I * ((-1 : ℂ) ^ ((t - 1) / 2)) := by
      intro h hh
      have hh0 : h ∈ Hmid := hh
      simp only [Hmid, antipodal_Hmid, mem_filter] at hh0
      have hh' : 2 * h = k - 1 := hh0.2
      dsimp [f]
      exact antipodal_exp_mid (k := k) (t := t) (h := h) hk htodd hh'
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    ring
  calc
    (∑ h ∈ H, f h)
        = (∑ h ∈ Hminus, f h) + (∑ h ∈ Hmid, f h) + (∑ h ∈ Hplus, f h) := hHsum
    _ = (∑ h ∈ Hminus, f h) + (∑ h ∈ Hmid, f h)
          + (∑ h ∈ Hminus, f (k - 1 - h)) := by rw [hplus_sum]
    _ = (∑ h ∈ Hminus, (f h + f (k - 1 - h))) + (∑ h ∈ Hmid, f h) := by
        rw [Finset.sum_add_distrib]
        ring
    _ = (∑ h ∈ Hminus, (2 * Complex.I *
          (Real.sin ((2 * h + 1 : ℕ) * antipodal_angle k t) : ℂ)))
          + (∑ h ∈ Hmid, f h) := by
        apply congrArg₂ _ ?_ rfl
        apply Finset.sum_congr rfl
        intro h hh
        have hh0 : h ∈ Hminus := hh
        simp only [Hminus, antipodal_Hminus, mem_filter] at hh0
        have hh' : 2 * h < k - 1 := hh0.2
        have hpairh := antipodal_exp_pair (k := k) (t := t) (h := h) hk htodd hh'
        dsimp [f]
        linear_combination hpairh
    _ = 2 * Complex.I *
          (∑ h ∈ Hminus,
            (Real.sin ((2 * h + 1 : ℕ) * antipodal_angle k t) : ℂ))
          + Complex.I * ((-1 : ℂ) ^ ((t - 1) / 2)) * (Hmid.card : ℂ) := by
        rw [← Finset.mul_sum, hmid_sum]

/-! **Palindromic modulus formula.**  Pairing `h` with `k-1-h` converts the
exponential sum in the odd-mode formula into `2i sin((2h+1)θ)`, while the
middle point contributes `i (-1)^{(t-1)/2}`.  Taking moduli gives the
stated formula. -/

/-- Proposition `prop:palindromic`: the exact modulus formula for palindromic
hole sets. -/
theorem antipodal_palindromic_modulus {H : Finset ℕ}
    (hH : H ⊆ range k) (hpal : H.image (fun h => k - 1 - h) = H)
    {t : ℕ} (ht0 : 0 < t) (ht2 : t < 2 * k) (htodd : Odd t) :
    ‖fourierSum (swappedHoles k H) (t : ZMod (2 * k))‖
      = ‖(1 / (Real.sin (antipodal_angle k t) : ℂ))
          - 4 * (∑ h ∈ antipodal_Hminus k H,
              (Real.sin ((2 * h + 1 : ℕ) * antipodal_angle k t) : ℂ))
          - 2 * ((antipodal_Hmid k H).card : ℂ) *
              ((-1 : ℂ) ^ ((t - 1) / 2))‖ := by
  let θ : ℝ := antipodal_angle k t
  let A : ℂ := ∑ h ∈ antipodal_Hminus k H,
    (Real.sin ((2 * h + 1 : ℕ) * antipodal_angle k t) : ℂ)
  let s : ℂ := (-1 : ℂ) ^ ((t - 1) / 2)
  let ε : ℂ := ((antipodal_Hmid k H).card : ℂ)
  have hsum := antipodal_palindromic_sum_exp (k := k) (H := H) hH hpal htodd
  have hnorm := antipodal_fourierSum_swappedHoles_odd_norm hH ht0 ht2 htodd
  have hfactor : Complex.I / (Real.sin θ : ℂ) -
      2 * (2 * Complex.I * A + Complex.I * s * ε)
      = Complex.I * (1 / (Real.sin θ : ℂ) - 4 * A - 2 * ε * s) := by
    ring
  rw [hnorm, hsum]
  dsimp [θ, A, s, ε] at hfactor ⊢
  rw [hfactor, norm_mul, norm_I, one_mul]

/-- The reflection `x ↦ (k-1) - x` stabilizes every palindromic `A_H`. -/
lemma antipodal_palindromic_reflection {H : Finset ℕ}
    (hH : H ⊆ range k) (hpal : H.image (fun h => k - 1 - h) = H) :
    (swappedHoles k H).image
        (fun X : ZMod (2 * k) => ((k - 1 : ℕ) : ZMod (2 * k)) - X)
      = swappedHoles k H := by
  have hk : 0 < k := halfInterval_pos
  have hcond : antipodal_reflectCondition k H (k - 1) 0 := by
    intro x hx
    have hxle : x ≤ k - 1 := by omega
    have hidx : antipodal_reflectIndex k (k - 1) x = k - 1 - x := by
      dsimp [antipodal_reflectIndex]
      rw [if_pos hxle]
    have hmem : k - 1 - x ∈ H ↔ x ∈ H := by
      constructor
      · intro h'
        have hxeq : x = k - 1 - (k - 1 - x) := by omega
        rw [hxeq]
        rw [← hpal]
        exact mem_image.mpr ⟨k - 1 - x, h', rfl⟩
      · intro h
        rw [← hpal]
        exact mem_image.mpr ⟨x, h, rfl⟩
    simp only [hidx, hmem, Nat.add_zero]
    rw [if_neg (by omega : ¬ k - 1 < x), Nat.add_zero]
  have h := (antipodal_reflection_stabilizes_iff (k := k) (H := H) hH
    (a := k - 1) (η := 0) (by omega) (Or.inl rfl)).mpr hcond
  simpa using h

/-! **Palindromic holes fail the sumset property.**  The reflection
`e_{k-1,-1}` preserves `A_H`, so the sumset property fails (the Lean
statement assumes `k ≥ 2`, automatic in the paper's range `k ≥ 3`). -/

/-- Palindromic holes always obstruct the sumset property (for `k ≥ 2`). -/
theorem antipodal_palindromic_not_sumsetProperty {H : Finset ℕ}
    (hH : H ⊆ range k) (hpal : H.image (fun h => k - 1 - h) = H)
    (hk : 2 ≤ k) :
    ¬ IsSumsetProperty (swappedHoles k H) := by
  intro hSP
  have href := antipodal_palindromic_reflection hH hpal
  have hmiss : (((k - 1 : ℕ) : ZMod (2 * k))) ∉
      sumset (swappedHoles k H)
        (dilatedCompl (swappedHoles k H) (1 : (ZMod (2 * k))ˣ)) :=
    (antipodal_missing_one_iff_reflection _).mpr href
  have hSP' := hSP (1 : (ZMod (2 * k))ˣ) ((k - 1 : ℕ) : ZMod (2 * k))
  simp only [ZModInstantiation.mulUnitAddEquiv] at hSP'
  have hcon := hSP'.mp hmiss
  exact antipodal_one_ne_neg_one_of_two_le hk hcon.1



/-! ## Spectrum statements for arbitrary frequencies `ξ ∈ Z_{2k}` -/

lemma antipodal_fourierSum_swappedHoles_even_general {H : Finset ℕ}
    (hH : H ⊆ range k) {ξ : ZMod (2 * k)} (hξ : ξ ≠ 0) (heven : Even ξ.val) :
    fourierSum (swappedHoles k H) ξ = 0 := by
  have hpos : 0 < ξ.val := by
    by_contra h
    have h0 : ξ.val = 0 := by omega
    apply hξ
    rw [← ZMod.natCast_zmod_val ξ, h0]
    simp
  have hlt : ξ.val < 2 * k := ZMod.val_lt ξ
  rw [← ZMod.natCast_zmod_val ξ]
  exact antipodal_fourierSum_swappedHoles_even hH hpos hlt heven

/-! The even/odd spectrum results restated for arbitrary residue classes
`ξ ∈ ZMod (2k)` using the canonical representative `ξ.val`. -/

lemma antipodal_fourierSum_swappedHoles_odd_general {H : Finset ℕ}
    (hH : H ⊆ range k) {ξ : ZMod (2 * k)} (hξ : ξ ≠ 0) (hodd : Odd ξ.val) :
    fourierSum (swappedHoles k H) ξ
      = Complex.exp (-(antipodal_angle k ξ.val : ℂ) * Complex.I) *
          ((Complex.I / (Real.sin (antipodal_angle k ξ.val) : ℂ))
            - 2 * ∑ h ∈ H,
                Complex.exp ((2 * (h : ℂ) + 1) *
                  (antipodal_angle k ξ.val : ℂ) * Complex.I)) := by
  have hpos : 0 < ξ.val := by
    by_contra h
    have h0 : ξ.val = 0 := by omega
    apply hξ
    rw [← ZMod.natCast_zmod_val ξ, h0]
    simp
  have hlt : ξ.val < 2 * k := ZMod.val_lt ξ
  calc
    fourierSum (swappedHoles k H) ξ
        = fourierSum (swappedHoles k H) ((ξ.val : ℕ) : ZMod (2 * k)) := by
            rw [ZMod.natCast_zmod_val ξ]
    _ = Complex.exp (-(antipodal_angle k ξ.val : ℂ) * Complex.I) *
          ((Complex.I / (Real.sin (antipodal_angle k ξ.val) : ℂ))
            - 2 * ∑ h ∈ H,
                Complex.exp ((2 * (h : ℂ) + 1) *
                  (antipodal_angle k ξ.val : ℂ) * Complex.I)) :=
        antipodal_fourierSum_swappedHoles_odd hH hpos hlt hodd

lemma antipodal_fourierSum_swappedHoles_odd_bounds_general {H : Finset ℕ}
    (hH : H ⊆ range k) {ξ : ZMod (2 * k)} (hξ : ξ ≠ 0) (hodd : Odd ξ.val) :
    (1 / |Real.sin (antipodal_angle k ξ.val)| - 2 * (H.card : ℝ)
        ≤ ‖fourierSum (swappedHoles k H) ξ‖) ∧
      (‖fourierSum (swappedHoles k H) ξ‖
        ≤ 1 / |Real.sin (antipodal_angle k ξ.val)| + 2 * (H.card : ℝ)) := by
  have hpos : 0 < ξ.val := by
    by_contra h
    have h0 : ξ.val = 0 := by omega
    apply hξ
    rw [← ZMod.natCast_zmod_val ξ, h0]
    simp
  have hlt : ξ.val < 2 * k := ZMod.val_lt ξ
  have hcast : ((ξ.val : ℕ) : ZMod (2 * k)) = ξ := ZMod.natCast_zmod_val ξ
  have hb := antipodal_fourierSum_swappedHoles_odd_bounds hH hpos hlt hodd
  simpa [hcast] using hb



/-- Under spectral separation and absence of reflections, the affine stabilizer
of `A_H` is trivial, so `A_H` is a strong dichotomy with polarity `x ↦ x + k`. -/
theorem antipodal_trivial_stabilizer_of_no_reflection {r : ℕ} (hr : 1 ≤ r)
    (hgap : 4 * (r : ℝ) <
      1 / Real.sin (theta k) - 1 / Real.sin (3 * theta k))
    {H : Finset ℕ} (hH : H ⊆ range k) (hcard : H.card = r)
    (hnorefl : ∀ u : ZMod (2 * k),
      (swappedHoles k H).image (fun a => u - a) ≠ swappedHoles k H) :
    ∀ (v : (ZMod (2 * k))ˣ) (u : ZMod (2 * k)),
      (swappedHoles k H).image (fun x => (v : ZMod (2 * k)) * x + u) =
        swappedHoles k H → v = 1 ∧ u = 0 := by
  have hSP := (antipodal_isSumsetProperty_iff_no_reflection hr hgap hH hcard).mpr hnorefl
  intro v u hfix
  let w : (ZMod (2 * k))ˣ := -v
  have hw_eq : (w : ZMod (2 * k)) = -(v : ZMod (2 * k)) := by
    simp [w]
  have hfix' : (swappedHoles k H).image
      (fun a => u - (w : ZMod (2 * k)) * a) = swappedHoles k H := by
    have hfun : (fun a : ZMod (2 * k) => u - (w : ZMod (2 * k)) * a)
        = fun a => (v : ZMod (2 * k)) * a + u := by
      funext a
      rw [hw_eq]
      ring
    rw [hfun]
    exact hfix
  have hmiss : u ∉ sumset (swappedHoles k H)
      (dilatedCompl (swappedHoles k H) w) :=
    (antipodal_missing_dilatedCompl_iff (A := swappedHoles k H) w u).mpr hfix'
  have hSP' := hSP w u
  simp only [ZModInstantiation.mulUnitAddEquiv] at hSP'
  have hres := hSP'.mp hmiss
  have hwneg : w = -1 := hres.1
  have hv1 : v = 1 := by
    have : -w = 1 := by rw [hwneg]; simp
    simpa [w] using this
  exact ⟨hv1, hres.2⟩

/-! **Strong dichotomy and polarity uniqueness.**  Absence of reflections
and the spectral gap make the affine stabilizer trivial, and
`comp A_H = A_H + k` identifies the unique polarity as `e_{k,1}`. -/

/-- Packaging of Corollary `cor:r-hole-SP` item 3: under spectral separation
and absence of reflections, `A_H` is a self-complementary half-set with trivial
affine stabilizer, and `x ↦ x + k` is a polarity. -/
theorem antipodal_strong_dichotomy_of_no_reflection {r : ℕ} (hr : 1 ≤ r)
    (hgap : 4 * (r : ℝ) <
      1 / Real.sin (theta k) - 1 / Real.sin (3 * theta k))
    {H : Finset ℕ} (hH : H ⊆ range k) (hcard : H.card = r)
    (hnorefl : ∀ u : ZMod (2 * k),
      (swappedHoles k H).image (fun a => u - a) ≠ swappedHoles k H) :
    (swappedHoles k H).card = k ∧
      (swappedHoles k H)ᶜ =
        (swappedHoles k H).image
          (fun x : ZMod (2 * k) => (1 : ZMod (2 * k)) * x + (k : ZMod (2 * k))) ∧
      (∀ (v : (ZMod (2 * k))ˣ) (u : ZMod (2 * k)),
        (swappedHoles k H).image (fun x => (v : ZMod (2 * k)) * x + u) =
          swappedHoles k H → v = 1 ∧ u = 0) := by
  refine ⟨card_swappedHoles hH, ?_, ?_⟩
  · have hshift := comp_swappedHoles_eq_shift (k := k) H hH
    simpa [mul_one] using hshift
  · exact antipodal_trivial_stabilizer_of_no_reflection hr hgap hH hcard hnorefl



/-- Uniqueness of the polarity `x ↦ x + k` under spectral separation and
absence of reflections. -/
theorem antipodal_polarity_unique_of_no_reflection {r : ℕ} (hr : 1 ≤ r)
    (hgap : 4 * (r : ℝ) <
      1 / Real.sin (theta k) - 1 / Real.sin (3 * theta k))
    {H : Finset ℕ} (hH : H ⊆ range k) (hcard : H.card = r)
    (hnorefl : ∀ u : ZMod (2 * k),
      (swappedHoles k H).image (fun a => u - a) ≠ swappedHoles k H)
    (v : (ZMod (2 * k))ˣ) (u : ZMod (2 * k))
    (hg : (swappedHoles k H).image
      (fun x => (v : ZMod (2 * k)) * x + u) = (swappedHoles k H)ᶜ) :
    v = 1 ∧ u = (k : ZMod (2 * k)) := by
  have htriv := antipodal_trivial_stabilizer_of_no_reflection
    hr hgap hH hcard hnorefl
  have hshift := comp_swappedHoles_eq_shift (k := k) H hH
  have h1 : ((swappedHoles k H).image
      (fun x => (v : ZMod (2 * k)) * x + u)).image
        (fun y : ZMod (2 * k) => y - (k : ZMod (2 * k))) =
      swappedHoles k H := by
    rw [hg, hshift, Finset.image_image]
    have hfun : ((fun y : ZMod (2 * k) => y - (k : ZMod (2 * k))) ∘
        fun x : ZMod (2 * k) => x + (k : ZMod (2 * k))) = id := by
      funext x
      simp
    rw [hfun, Finset.image_id]
  have h2 : ((swappedHoles k H).image
      (fun x => (v : ZMod (2 * k)) * x + u)).image
        (fun y : ZMod (2 * k) => y - (k : ZMod (2 * k))) =
      (swappedHoles k H).image
        (fun x => (v : ZMod (2 * k)) * x + (u - (k : ZMod (2 * k)))) := by
    rw [Finset.image_image]
    congr 1
    funext x
    dsimp only [Function.comp_apply]
    ring
  have hF : (swappedHoles k H).image
      (fun x => (v : ZMod (2 * k)) * x + (u - (k : ZMod (2 * k)))) =
      swappedHoles k H := by
    rw [← h2]
    exact h1
  have hres := htriv v (u - (k : ZMod (2 * k))) hF
  exact ⟨hres.1, sub_eq_zero.mp hres.2⟩



end PuncturedIntervalSumsets


/-!
# Chapter 12. Arithmetic-progression holes

*Source module: `PuncturedIntervalArithmeticProgressions.lean`.*

When `H = {a + jd : 0 ≤ j < r}` with `gcd(d, 2k) = 1`, the odd-frequency
Fourier formula sums as a geometric progression.  With `q = r-1` the result
is

  S_{A_H}(ξ) = e^{-i θ_ξ} ( i / sin θ_ξ
      - 2 e^{i(2a + qd + 1) θ_ξ} sin((q+1)d θ_ξ) / sin(d θ_ξ) ).

The chapter works in the namespace `PuncturedIntervalSumsets.M7Ap` to keep
its local geometric-sum notation separate from the main namespace.
-/


set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

open Finset Complex
open scoped BigOperators

namespace PuncturedIntervalSumsets
namespace M7Ap

/-- The standard character on `ZMod (2k)`, evaluated at a natural cast, is
the corresponding power of the explicit root `zeta k`. -/
lemma stdAddChar_natCast_eq_zeta_pow {k j : ℕ} [NeZero (2 * k)] (hk : 0 < k) :
    ZMod.stdAddChar (j : ZMod (2 * k)) = zeta k ^ j := by
  rw [zeta_pow_eq_exp k j hk]
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h2kC : (2 * k : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hkC
  rw [show (j : ZMod (2 * k)) = ((j : ℤ) : ZMod (2 * k)) by norm_num,
    ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp

/-- Fourier sum of a natural-number image, written with the explicit root. -/
lemma fourierSum_image_natCast_eq_rootSum {k : ℕ} [NeZero (2 * k)] (hk : 0 < k)
    (S : Finset ℕ) (hS : S ⊆ range (2 * k)) (t : ℕ) :
    fourierSum (S.image fun i : ℕ => (i : ZMod (2 * k))) (t : ZMod (2 * k)) =
      ∑ i ∈ S, zeta k ^ (t * i) := by
  classical
  rw [fourierSum, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [show (i : ZMod (2 * k)) * (t : ZMod (2 * k)) =
      ((t * i : ℕ) : ZMod (2 * k)) by push_cast; ring]
    exact stdAddChar_natCast_eq_zeta_pow hk
  · intro a ha b hb hab
    have ha' := mem_range.mp (hS ha)
    have hb' := mem_range.mp (hS hb)
    have h := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at h

lemma fourierSum_halfInterval_eq_rootSum {k : ℕ} [NeZero (2 * k)] (hk : 0 < k)
    (t : ℕ) :
    fourierSum (halfInterval k) (t : ZMod (2 * k)) =
      ∑ i ∈ range k, zeta k ^ (t * i) := by
  apply fourierSum_image_natCast_eq_rootSum hk
  intro i hi
  exact mem_range.mpr (by have := mem_range.mp hi; omega)

lemma fourierSum_holeCast_eq_rootSum {k : ℕ} [NeZero (2 * k)] (hk : 0 < k)
    {H : Finset ℕ} (hH : H ⊆ range k) (t : ℕ) :
    fourierSum (holeCast k H) (t : ZMod (2 * k)) =
      ∑ h ∈ H, zeta k ^ (t * h) := by
  apply fourierSum_image_natCast_eq_rootSum hk
  intro h hh
  exact mem_range.mpr (by have := mem_range.mp (hH hh); omega)

/-- Fourier sum of the antipodally shifted holes. -/
lemma fourierSum_holeShift_eq_rootSum {k : ℕ} [NeZero (2 * k)] (hk : 0 < k)
    {H : Finset ℕ} (hH : H ⊆ range k) (t : ℕ) :
    fourierSum (holeShift k H) (t : ZMod (2 * k)) =
      (-1) ^ t * ∑ h ∈ H, zeta k ^ (t * h) := by
  classical
  rw [fourierSum, holeShift, Finset.sum_image]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    rw [show ((h : ZMod (2 * k)) + (k : ZMod (2 * k))) * (t : ZMod (2 * k)) =
      (h : ZMod (2 * k)) * (t : ZMod (2 * k)) + (k : ZMod (2 * k)) * (t : ZMod (2 * k)) by ring,
      AddChar.map_add_eq_mul]
    have hh' : (h : ZMod (2 * k)) * (t : ZMod (2 * k)) =
        ((t * h : ℕ) : ZMod (2 * k)) := by push_cast; ring
    have hk' : (k : ZMod (2 * k)) * (t : ZMod (2 * k)) =
        ((t * k : ℕ) : ZMod (2 * k)) := by push_cast; ring
    rw [hh', hk', stdAddChar_natCast_eq_zeta_pow hk,
      stdAddChar_natCast_eq_zeta_pow hk]
    have htk : zeta k ^ (t * k) = (-1) ^ t := by
      rw [Nat.mul_comm t k, pow_mul, zeta_pow_k k (by omega)]
    rw [htk]
    ring
  · intro a ha b hb hab
    have h := congrArg ZMod.val hab
    rw [val_holeShift ha hH, val_holeShift hb hH] at h
    omega

/-- Exact root-of-unity sum for an arbitrary antipodal swapped-hole set. -/
lemma fourierSum_swappedHoles_eq_rootSum {k : ℕ} [NeZero (2 * k)] (hk : 0 < k)
    {H : Finset ℕ} (hH : H ⊆ range k) (t : ℕ) :
    fourierSum (swappedHoles k H) (t : ZMod (2 * k)) =
      (∑ i ∈ range k, zeta k ^ (t * i)) +
        ((-1) ^ t - 1) * ∑ h ∈ H, zeta k ^ (t * h) := by
  classical
  have hC := holeCast_subset_halfInterval (k := k) hH
  have hD := disjoint_halfInterval_holeShift (k := k) hH
  have hdisj : Disjoint (halfInterval k \ holeCast k H) (holeShift k H) :=
    hD.mono_left sdiff_subset
  rw [swappedHoles, fourierSum, Finset.sum_union hdisj]
  change (∑ x ∈ halfInterval k \ holeCast k H,
      ZMod.stdAddChar (x * (t : ZMod (2 * k)))) +
    (∑ x ∈ holeShift k H, ZMod.stdAddChar (x * (t : ZMod (2 * k)))) = _
  have hsplit := Finset.sum_sdiff (f := fun x : ZMod (2 * k) =>
    ZMod.stdAddChar (x * (t : ZMod (2 * k)))) hC
  have hI := fourierSum_halfInterval_eq_rootSum (k := k) hk t
  have hC' := fourierSum_holeCast_eq_rootSum (k := k) hk hH t
  have hS := fourierSum_holeShift_eq_rootSum (k := k) hk hH t
  rw [fourierSum] at hI hC' hS
  rw [hI] at hsplit
  rw [hC'] at hsplit
  rw [hS]
  linear_combination hsplit

/-! The odd-frequency formula in the explicit-root language of this
namespace; this is the starting point for summing over an arithmetic
progression. -/

lemma fourierSum_swappedHoles_odd {k : ℕ} [NeZero (2 * k)] (hk : 0 < k)
    {H : Finset ℕ} (hH : H ⊆ range k) {t : ℕ}
    (ht0 : 0 < t) (ht2 : t < 2 * k) (ho : Odd t) :
    fourierSum (swappedHoles k H) (t : ZMod (2 * k)) =
      2 / (1 - zeta k ^ t) - 2 * ∑ h ∈ H, zeta k ^ (t * h) := by
  rw [fourierSum_swappedHoles_eq_rootSum hk hH t,
    sum_range_zeta_pow hk ht0 ht2, ho.neg_one_pow]
  ring

/-- The finite arithmetic progression `a, a+d, …, a+(r-1)d`. -/
def apHoles (a d r : ℕ) : Finset ℕ :=
  (range r).image fun j => a + j * d

/-- The leading antipodal mode in exponential form. -/
lemma two_div_one_sub_sq_exp (E : ℂ) (hE : E ≠ 0) (hden : 1 - E ^ 2 ≠ 0) :
    2 / (1 - E ^ 2) = E⁻¹ * (I / ((E⁻¹ - E) * I / 2)) := by
  field_simp [hE, hden, Complex.I_ne_zero]

/-- A real sine quotient as a quotient of exponentials (positive sign convention). -/
lemma real_sin_ratio_eq_exp_pos (x : ℝ) (r : ℕ) :
    (Real.sin (r * x) : ℂ) / (Real.sin x : ℂ) =
      (Complex.exp (I * (r * x : ℂ)) - Complex.exp (-(I * (r * x : ℂ)))) /
        (Complex.exp (I * (x : ℂ)) - Complex.exp (-(I * (x : ℂ)))) := by
  rw [Complex.ofReal_sin, Complex.ofReal_sin]
  simp only [Complex.sin]
  push_cast
  field_simp [Complex.I_ne_zero]
  rw [← neg_div_neg_eq
    (Complex.exp (-((r : ℂ) * (x : ℂ) * I)) - Complex.exp ((r : ℂ) * (x : ℂ) * I))
    (Complex.exp (-((x : ℂ) * I)) - Complex.exp ((x : ℂ) * I))]
  congr 1 <;> ring

/-- The geometric ratio with its arithmetic-progression phase factored out. -/
lemma geom_ratio_eq_exp_phase (E : ℂ) (hE : E ≠ 0) (q : ℕ) (hden : E ^ 2 - 1 ≠ 0) :
    (E ^ (2 * (q + 1)) - 1) / (E ^ 2 - 1) =
      E ^ q * ((E ^ (q + 1) - (E ^ (q + 1))⁻¹) / (E - E⁻¹)) := by
  rw [show 2 * (q + 1) = (q + 1) * 2 by omega, pow_mul]
  field_simp [hE, hden]
  ring

/-- Exponential sum over an arithmetic progression, with the sine quotient
and its midpoint phase separated. -/
lemma sum_range_exp_arith (c x : ℝ) (q : ℕ)
    (hE2 : (Complex.exp (I * (x : ℂ))) ^ 2 ≠ 1) :
    (∑ j ∈ range (q + 1), Complex.exp (I * ((c + 2 * (j : ℝ) * x : ℝ) : ℂ))) =
      Complex.exp (I * ((c + (q : ℝ) * x : ℝ) : ℂ)) *
        ((Real.sin ((q + 1 : ℕ) * x) : ℂ) / (Real.sin x : ℂ)) := by
  let E : ℂ := Complex.exp (I * (x : ℂ))
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hE2' : E ^ 2 ≠ 1 := hE2
  have hpow (j : ℕ) :
      Complex.exp (I * ((c + 2 * (j : ℝ) * x : ℝ) : ℂ)) =
        Complex.exp (I * (c : ℂ)) * (E ^ 2) ^ j := by
    calc
      Complex.exp (I * ((c + 2 * (j : ℝ) * x : ℝ) : ℂ)) =
          Complex.exp (I * (c : ℂ) + (2 * j : ℕ) * (I * (x : ℂ))) := by
        congr 1
        push_cast
        ring
      _ = Complex.exp (I * (c : ℂ)) * Complex.exp ((2 * j : ℕ) * (I * (x : ℂ))) := by
        rw [Complex.exp_add]
      _ = Complex.exp (I * (c : ℂ)) * E ^ (2 * j) := by
        rw [Complex.exp_nat_mul]
      _ = Complex.exp (I * (c : ℂ)) * (E ^ 2) ^ j := by rw [pow_mul]
  have hEp (r : ℕ) : E ^ r = Complex.exp (I * ((r * x : ℝ) : ℂ)) := by
    calc
      E ^ r = Complex.exp ((r : ℂ) * (I * (x : ℂ))) :=
        (Complex.exp_nat_mul (I * (x : ℂ)) r).symm
      _ = Complex.exp (I * ((r * x : ℝ) : ℂ)) := by
        congr 1
        push_cast
        ring
  have hEp_inv (r : ℕ) :
      (E ^ r)⁻¹ = Complex.exp (-(I * ((r * x : ℝ) : ℂ))) := by
    rw [hEp, ← Complex.exp_neg]
  have hE_inv : E⁻¹ = Complex.exp (-(I * (x : ℂ))) := by
    dsimp [E]
    rw [← Complex.exp_neg]
  have hratio :
      ((E ^ 2) ^ (q + 1) - 1) / (E ^ 2 - 1) =
        E ^ q * ((E ^ (q + 1) - (E ^ (q + 1))⁻¹) / (E - E⁻¹)) := by
    simpa only [pow_mul] using
      (geom_ratio_eq_exp_phase E hE q (sub_ne_zero.mpr hE2'))
  calc
    (∑ j ∈ range (q + 1), Complex.exp (I * ((c + 2 * (j : ℝ) * x : ℝ) : ℂ))) =
        ∑ j ∈ range (q + 1), Complex.exp (I * (c : ℂ)) * (E ^ 2) ^ j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hpow j
    _ = Complex.exp (I * (c : ℂ)) * (((E ^ 2) ^ (q + 1) - 1) / (E ^ 2 - 1)) := by
      rw [← Finset.mul_sum, geom_sum_eq hE2']
    _ = Complex.exp (I * (c : ℂ)) *
        (E ^ q * ((E ^ (q + 1) - (E ^ (q + 1))⁻¹) / (E - E⁻¹))) := by rw [hratio]
    _ = (Complex.exp (I * (c : ℂ)) * E ^ q) *
        ((E ^ (q + 1) - (E ^ (q + 1))⁻¹) / (E - E⁻¹)) := by ring
    _ = Complex.exp (I * ((c + (q : ℝ) * x : ℝ) : ℂ)) *
        ((E ^ (q + 1) - (E ^ (q + 1))⁻¹) / (E - E⁻¹)) := by
      rw [hEp, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    _ = _ := by
      rw [real_sin_ratio_eq_exp_pos, hEp_inv (q + 1), hE_inv]
      rw [hEp (q + 1), show E = Complex.exp (I * (x : ℂ)) from rfl]
      push_cast
      ring

/-- The angle `θ_{k,t} = πt/(2k)` attached to a Fourier mode. -/
noncomputable def modeAngle (k t : ℕ) : ℝ := (t : ℝ) * Real.pi / (2 * (k : ℝ))

lemma zeta_pow_eq_exp_modeAngle {k t : ℕ} (hk : 0 < k) :
    zeta k ^ t = Complex.exp (I * ((2 * modeAngle k t : ℝ) : ℂ)) := by
  rw [zeta_pow_eq_exp k t hk]
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  congr 1
  dsimp [modeAngle]
  push_cast
  field_simp

lemma zeta_pow_mul_eq_exp_modeAngle {k t h : ℕ} (hk : 0 < k) :
    zeta k ^ (t * h) =
      Complex.exp (I * ((2 * (h : ℝ) * modeAngle k t : ℝ) : ℂ)) := by
  rw [zeta_pow_eq_exp k (t * h) hk]
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  congr 1
  dsimp [modeAngle]
  push_cast
  field_simp

lemma zeta_pow_mul_eq_exp_neg_add {k t h : ℕ} (hk : 0 < k) :
    zeta k ^ (t * h) = Complex.exp (-(I * (modeAngle k t : ℂ))) *
      Complex.exp (I * (((2 * (h : ℝ) + 1) * modeAngle k t : ℝ) : ℂ)) := by
  rw [zeta_pow_mul_eq_exp_modeAngle hk, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma zeta_pow_mul_ne_one_of_coprime {k t d : ℕ} [NeZero (2 * k)] (hk : 0 < k)
    (ht0 : 0 < t) (ht2 : t < 2 * k) (hgcd : Nat.gcd d (2 * k) = 1) :
    zeta k ^ (t * d) ≠ 1 := by
  intro hq
  have hchar : ZMod.stdAddChar ((t * d : ℕ) : ZMod (2 * k)) =
      ZMod.stdAddChar (0 : ZMod (2 * k)) := by
    rw [stdAddChar_natCast_eq_zeta_pow hk, hq]
    simp
  have hzero : ((t * d : ℕ) : ZMod (2 * k)) = 0 :=
    ZMod.injective_stdAddChar hchar
  have hdvd : 2 * k ∣ t * d := (ZMod.natCast_eq_zero_iff _ _).mp hzero
  have hcop : Nat.Coprime (2 * k) d := by
    simpa only [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm] using hgcd
  have htvd : 2 * k ∣ t := hcop.dvd_of_dvd_mul_right hdvd
  have := Nat.le_of_dvd ht0 htvd
  omega

lemma sum_apHoles_eq_exp_arith {k a d t q : ℕ} [NeZero (2 * k)]
    (hk : 0 < k) (hd : 0 < d) :
    (∑ h ∈ apHoles a d (q + 1), zeta k ^ (t * h)) =
      Complex.exp (-(I * (modeAngle k t : ℂ))) *
        ∑ j ∈ range (q + 1), Complex.exp
          (I * ((((2 * (a : ℝ) + 1) * modeAngle k t +
            2 * (j : ℝ) * ((d : ℝ) * modeAngle k t) : ℝ) : ℂ))) := by
  classical
  rw [apHoles, Finset.sum_image]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [zeta_pow_mul_eq_exp_neg_add hk]
    congr 2
    push_cast
    ring
  · intro i hi j hj hij
    change a + i * d = a + j * d at hij
    apply Nat.mul_right_cancel hd
    omega

/-- The leading term `2/(1-ζ^t)` in the article's phase/sine form. -/
lemma two_div_one_sub_zeta_pow_eq_exp {k t : ℕ} (hk : 0 < k)
    (hq : zeta k ^ t ≠ 1) :
    2 / (1 - zeta k ^ t) = Complex.exp (-(I * (modeAngle k t : ℂ))) *
      (I / (Real.sin (modeAngle k t) : ℂ)) := by
  let E : ℂ := Complex.exp (I * (modeAngle k t : ℂ))
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hzeta : zeta k ^ t = E ^ 2 := by
    rw [zeta_pow_eq_exp_modeAngle hk]
    dsimp [E]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hden : 1 - E ^ 2 ≠ 0 := by
    rw [← hzeta]
    exact sub_ne_zero.mpr (Ne.symm hq)
  have hsin : (E⁻¹ - E) * I / 2 = (Real.sin (modeAngle k t) : ℂ) := by
    rw [Complex.ofReal_sin]
    dsimp [E]
    simp only [Complex.sin, ← Complex.exp_neg]
    congr 2
    ring_nf
  have hEinv : E⁻¹ = Complex.exp (-(I * (modeAngle k t : ℂ))) := by
    dsimp [E]
    rw [← Complex.exp_neg]
  rw [hzeta, two_div_one_sub_sq_exp E hE hden, hsin, hEinv]

/-! **The arithmetic-progression Fourier formula.**  For
`H = {a + jd : 0 ≤ j < q+1}` and `gcd(d, 2k) = 1`, the powers
`ζ_k^{td}` are never `1` for odd `t` with `0 < t < 2k`, so the geometric
sum over `j` evaluates exactly.  This is equation `eq:ap-mode` with
`r = q+1`. -/

/-- Exact Fourier formula for an arithmetic-progression hole set with `r = q+1`
holes.  This is equation (eq:ap-mode) of the fused article, expressed using
the actual finite Fourier sum of `swappedHoles`. -/
theorem fourierSum_swappedHoles_apHoles_odd {k a d q t : ℕ} [NeZero (2 * k)]
    (hk : 0 < k) (hH : apHoles a d (q + 1) ⊆ range k)
    (hgcd : Nat.gcd d (2 * k) = 1)
    (ht0 : 0 < t) (ht2 : t < 2 * k) (ho : Odd t) :
    fourierSum (swappedHoles k (apHoles a d (q + 1))) (t : ZMod (2 * k)) =
      Complex.exp (-(I * (modeAngle k t : ℂ))) *
        (I / (Real.sin (modeAngle k t) : ℂ) -
          2 * Complex.exp (I * (((2 * a + q * d + 1 : ℕ) : ℝ) * modeAngle k t : ℂ)) *
            ((Real.sin (((q + 1 : ℕ) : ℝ) * (d : ℝ) * modeAngle k t) : ℂ) /
              (Real.sin ((d : ℝ) * modeAngle k t) : ℂ))) := by
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    have hh : 2 * k = 1 := by simpa [hd0] using hgcd
    omega
  have hqd : zeta k ^ (t * d) ≠ 1 :=
    zeta_pow_mul_ne_one_of_coprime hk ht0 ht2 hgcd
  have hq1 : zeta k ^ t ≠ 1 := zeta_pow_ne_one hk ht0 ht2
  rw [fourierSum_swappedHoles_odd hk hH ht0 ht2 ho,
    two_div_one_sub_zeta_pow_eq_exp hk hq1,
    sum_apHoles_eq_exp_arith hk hd]
  have hEd : zeta k ^ (t * d) =
      (Complex.exp (I * (((d : ℝ) * modeAngle k t : ℝ) : ℂ))) ^ 2 := by
    rw [zeta_pow_mul_eq_exp_modeAngle hk, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hE2 : (Complex.exp (I * (((d : ℝ) * modeAngle k t : ℝ) : ℂ))) ^ 2 ≠ 1 := by
    rw [← hEd]
    exact hqd
  rw [sum_range_exp_arith
    ((2 * (a : ℝ) + 1) * modeAngle k t) ((d : ℝ) * modeAngle k t) q hE2]
  push_cast
  ring_nf

end M7Ap
end PuncturedIntervalSumsets


/-!
# Chapter 13. Explicit counterexamples for arithmetic-progression holes

*Source module: `PuncturedIntervalAPCounterexamples.lean`.*

Two arithmetic-progression configurations show that natural uniform
strengthenings fail:

* `k = 6`, `H = {0,3}`: `A_H = {1,2,4,5,6,9}` has no period `6` and
  `A_H + 7·comp A_H = Z/12Z \ {8}`; this refutes the claim that `k = rd`
  forces period `2d`.
* `k = 16`, `H = {4,...,11}`: the exact moduli are
  `(√2-1) csc(π/32)` at frequency `1` and `(1+√2) csc(3π/32)` at frequency
  `3`; the former is strictly smaller.  Thus no hole-independent threshold
  follows from the single-frequency triangle estimate alone.
-/


set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

open Finset Complex
open scoped BigOperators
open PuncturedIntervalSumsets.M7Ap

namespace PuncturedIntervalSumsets

theorem ap_counterexample_k6_set :
    swappedHoles 6 ({0, 3} : Finset ℕ) = ({1, 2, 4, 5, 6, 9} : Finset (ZMod 12)) := by
  decide

theorem ap_counterexample_k6_not_period :
    (swappedHoles 6 ({0, 3} : Finset ℕ)).image (fun x => x + (6 : ZMod 12)) ≠
      swappedHoles 6 ({0, 3} : Finset ℕ) := by
  decide

theorem ap_counterexample_k6_sumset :
    sumset (swappedHoles 6 ({0, 3} : Finset ℕ))
      ((Finset.univ \ swappedHoles 6 ({0, 3} : Finset ℕ)).image
        (fun y => (7 : ZMod 12) * y)) = Finset.univ \ {8} := by
  decide

lemma exp_I_pi_div_two :
    Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
  convert Complex.exp_pi_div_two_mul_I using 1
  congr 1
  push_cast
  ring

lemma exp_I_pi :
    Complex.exp (I * ((Real.pi : ℝ) : ℂ)) = -1 := by
  convert Complex.exp_pi_mul_I using 1
  congr 1
  ring

lemma exp_I_three_pi_div_two :
    Complex.exp (I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -I := by
  rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring]
  push_cast
  rw [show I * ((Real.pi : ℂ) + (Real.pi : ℂ) / 2) =
    I * (Real.pi : ℂ) + I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_add, exp_I_pi, exp_I_pi_div_two]
  simp

lemma sin_three_pi_div_four :
    Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_four]

/-! **The `k = 16` counterexample: exact complex values.**  For
`H = {4,...,11}`, the AP formula at frequencies `1` and `3` reduces to
`S_A(1) = ((√2-1) i)/sin(π/32)` and
`S_A(3) = ((1+√2) i)/sin(3π/32)`. -/

theorem ap_counterexample_k16_fourier_one :
    fourierSum (swappedHoles 16 (apHoles 4 1 8)) 1 =
      Complex.exp (-(I * ((Real.pi : ℂ) / 32))) *
        ((((1 - Real.sqrt 2 : ℝ) : ℂ) * I) / (Real.sin (Real.pi / 32) : ℂ)) := by
  have h := fourierSum_swappedHoles_apHoles_odd
    (k := 16) (a := 4) (d := 1) (q := 7) (t := 1)
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.reduceAdd, Nat.reduceMul, one_mul] at h
  have hθ : modeAngle 16 1 = Real.pi / 32 := by norm_num [modeAngle]
  rw [hθ] at h
  have h8 : 8 * 1 * (Real.pi / 32) = Real.pi / 4 := by ring
  rw [h8] at h
  push_cast only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Complex.ofReal_one] at h
  have hexp : Complex.exp (I * (16 * ((Real.pi : ℂ) / 32))) = I := by
    convert exp_I_pi_div_two using 1
    congr 1
    push_cast
    ring
  rw [hexp, Real.sin_pi_div_four] at h
  rw [h]
  have hs : 0 < Real.sin (Real.pi / 32) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsC : (Real.sin (Real.pi / 32) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hs.ne'
  push_cast only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
  field_simp [hsC]

theorem ap_counterexample_k16_fourier_three :
    fourierSum (swappedHoles 16 (apHoles 4 1 8)) 3 =
      Complex.exp (-(I * (3 * (Real.pi : ℂ) / 32))) *
        ((((1 + Real.sqrt 2 : ℝ) : ℂ) * I) / (Real.sin (3 * Real.pi / 32) : ℂ)) := by
  have h := fourierSum_swappedHoles_apHoles_odd
    (k := 16) (a := 4) (d := 1) (q := 7) (t := 3)
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.reduceAdd, Nat.reduceMul, one_mul] at h
  have hθ : modeAngle 16 3 = 3 * Real.pi / 32 := by norm_num [modeAngle]
  rw [hθ] at h
  have h8 : 8 * 1 * (3 * Real.pi / 32) = 3 * Real.pi / 4 := by ring
  rw [h8] at h
  push_cast only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Complex.ofReal_one] at h
  have hexp : Complex.exp (I * (16 * (3 * (Real.pi : ℂ) / 32))) = -I := by
    convert exp_I_three_pi_div_two using 1
    congr 1
    push_cast
    ring
  rw [hexp, sin_three_pi_div_four] at h
  rw [h]
  have hs : 0 < Real.sin (3 * Real.pi / 32) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsC : (Real.sin (3 * Real.pi / 32) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hs.ne'
  push_cast only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
  field_simp [hsC]
  ring_nf

lemma norm_exp_neg_I_ofReal (x : ℝ) :
    ‖Complex.exp (-(I * (x : ℂ)))‖ = 1 := by
  convert Complex.norm_exp_I_mul_ofReal (-x) using 1
  congr 1
  push_cast
  ring_nf

theorem ap_counterexample_k16_norm_one :
    ‖fourierSum (swappedHoles 16 (apHoles 4 1 8)) 1‖ =
      (Real.sqrt 2 - 1) / Real.sin (Real.pi / 32) := by
  rw [ap_counterexample_k16_fourier_one]
  simp only [norm_div, norm_mul]
  have hE : ‖Complex.exp (-(I * ((Real.pi : ℂ) / 32)))‖ = 1 := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
      (norm_exp_neg_I_ofReal (Real.pi / 32))
  have hs : 0 < Real.sin (Real.pi / 32) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have habs : |1 - Real.sqrt 2| = Real.sqrt 2 - 1 := by
    rw [abs_of_neg (by linarith [Real.one_lt_sqrt_two])]
    ring
  rw [hE, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, habs]
  ring

theorem ap_counterexample_k16_norm_three :
    ‖fourierSum (swappedHoles 16 (apHoles 4 1 8)) 3‖ =
      (1 + Real.sqrt 2) / Real.sin (3 * Real.pi / 32) := by
  rw [ap_counterexample_k16_fourier_three]
  simp only [norm_div, norm_mul]
  have hE : ‖Complex.exp (-(I * (3 * (Real.pi : ℂ) / 32)))‖ = 1 := by
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      (norm_exp_neg_I_ofReal (3 * Real.pi / 32))
  have hs : 0 < Real.sin (3 * Real.pi / 32) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [hE, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs,
    abs_of_pos (by positivity : 0 < 1 + Real.sqrt 2)]
  ring

/-! **The spectral reversal.**  From the exact norms,
`(√2-1)/sin(π/32) < (1+√2)/sin(3π/32)`.  The proof uses `sin(3x) < 3 sin x`
and the elementary inequality `3(√2-1) ≤ 1+√2`, with no numerical
approximation. -/

/-- The stated `k=16` counterexample: the third Fourier modulus strictly
exceeds the first, so no threshold independent of the number of AP holes can
honour the usual first-mode separation. -/
theorem ap_counterexample_k16_modulus_lt :
    ‖fourierSum (swappedHoles 16 (apHoles 4 1 8)) 1‖ <
      ‖fourierSum (swappedHoles 16 (apHoles 4 1 8)) 3‖ := by
  rw [ap_counterexample_k16_norm_one, ap_counterexample_k16_norm_three]
  rw [show 3 * Real.pi / 32 = 3 * (Real.pi / 32) by ring]
  have hs1 : 0 < Real.sin (Real.pi / 32) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hs3 : 0 < Real.sin (3 * (Real.pi / 32)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  apply (div_lt_div_iff₀ hs1 hs3).2
  have hsin3lt : Real.sin (3 * (Real.pi / 32)) < 3 * Real.sin (Real.pi / 32) := by
    rw [Real.sin_three_mul]
    have hp : 0 < (Real.sin (Real.pi / 32)) ^ 3 := pow_pos hs1 3
    nlinarith
  have hmul := mul_lt_mul_of_pos_left hsin3lt (sub_pos.mpr Real.one_lt_sqrt_two)
  have hcoef : 3 * (Real.sqrt 2 - 1) ≤ 1 + Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num),
      sq_nonneg (Real.sqrt 2 - 2)]
  have hmul2 := mul_le_mul_of_nonneg_right hcoef hs1.le
  nlinarith [hmul, hmul2]

end PuncturedIntervalSumsets
/-!
# Part III. Boundary cuts and sharp small-k classification (article Section 4)
-/

/-!
# Chapter 14. Interval coverage and the arbitrary finite-support theorem

*Source: third and fourth blocks of `PuncturedIntervalRepairs.lean`.*

This chapter contains the coverage lemmas for intervals and the general
finite-support classification of antipodal swapped-hole sets.  Together
with the block-count definition from the fourth block, it supplies the
combinatorial engine used by the boundary-equality chapters and by the
single-hole classification.
-/

/-! ## Interval coverage, including the endpoint equality -/

namespace PuncturedIntervalSumsets

open Finset
open scoped BigOperators

/-- Adjacent blocks are included: the slope may equal the block length. -/
lemma repair_nat_interval_rep {L s t : ℕ}
    (hL : 0 < L) (hs : 0 < s) (hsL : s ≤ L)
    (ht : t ≤ (s + 1) * (L - 1)) :
    ∃ i < L, ∃ j < L, i + s * j = t := by
  by_cases hj : t / s < L
  · exact ⟨t % s, lt_of_lt_of_le (Nat.mod_lt _ hs) hsL,
      t / s, hj, Nat.mod_add_div _ _⟩
  · have hj' : L - 1 ≤ t / s := by omega
    have hlo : s * (L - 1) ≤ t :=
      (Nat.mul_le_mul_left s hj').trans (Nat.mul_div_le _ _)
    refine ⟨t - s * (L - 1), ?_, L - 1, by omega, ?_⟩
    · have ht' : t ≤ s * (L - 1) + (L - 1) := by nlinarith
      omega
    · omega

lemma repair_zmod_interval_rep {n L s : ℕ} [NeZero n]
    (hL : 0 < L) (hs : 0 < s) (hsL : s ≤ L)
    (hlen : n ≤ (s + 1) * (L - 1) + 1) (t : ZMod n) :
    ∃ i < L, ∃ j < L, (i : ZMod n) + (s : ZMod n) * (j : ZMod n) = t := by
  obtain ⟨i, hi, j, hj, hij⟩ := repair_nat_interval_rep hL hs hsL
    (show t.val ≤ (s + 1) * (L - 1) by have := ZMod.val_lt t; omega)
  refine ⟨i, hi, j, hj, ?_⟩
  calc
    (i : ZMod n) + (s : ZMod n) * (j : ZMod n) = ((i + s * j : ℕ) : ZMod n) := by norm_cast
    _ = (t.val : ZMod n) := by rw [hij]
    _ = t := ZMod.natCast_zmod_val t

lemma repair_shifted_interval_rep {n L s : ℕ} [NeZero n]
    (hL : 0 < L) (hs : 0 < s) (hsL : s ≤ L)
    (hlen : n ≤ (s + 1) * (L - 1) + 1) (c t : ZMod n) :
    (∃ i < L, ∃ j < L,
      (c + (i : ZMod n)) + (s : ZMod n) * (c + (j : ZMod n)) = t) ∧
    (∃ i < L, ∃ j < L,
      (c + (i : ZMod n)) - (s : ZMod n) * (c + (j : ZMod n)) = t) := by
  constructor
  · obtain ⟨i, hi, j, hj, hij⟩ := repair_zmod_interval_rep hL hs hsL hlen
      (t - c - (s : ZMod n) * c)
    refine ⟨i, hi, j, hj, ?_⟩
    linear_combination hij
  · obtain ⟨i, hi, j, hj, hij⟩ := repair_zmod_interval_rep hL hs hsL hlen
      (t - c + (s : ZMod n) * c + (s : ZMod n) * ((L - 1 : ℕ) : ZMod n))
    refine ⟨i, hi, L - 1 - j, by omega, ?_⟩
    rw [Nat.cast_sub (show j ≤ L - 1 by omega)]
    linear_combination hij

lemma repair_finite_support_coverage_bound {k M s : ℕ}
    (hk : 2 * M + 4 ≤ k) (hs : 3 ≤ s) :
    2 * k ≤ (s + 1) * ((k - 1 - M) - 1) + 1 := by
  have hL : ((k - 1 - M) - 1) = k - M - 2 := by omega
  rw [hL]
  have hk' : k - M - 2 + M + 2 = k := by omega
  nlinarith

end PuncturedIntervalSumsets



/-! ## Block count, reflection and the finite-support theorem -/

namespace PuncturedIntervalSumsets

open Finset
open scoped BigOperators

/-! `blockCount H` counts maximal contiguous blocks of a natural-number hole
set, and `reflectWithin M H` is the reflected set `{M - h : h ∈ H}`.  These
are the combinatorial quantities in the finite-support theorem. -/

/-- On sets omitting zero, this is the number of nonempty contiguous blocks. -/
def blockCount (H : Finset ℕ) : ℕ :=
  (H.filter fun h => h - 1 ∉ H).card

def reflectWithin (M : ℕ) (H : Finset ℕ) : Finset ℕ :=
  H.image fun h => M - h

variable {k : ℕ} [NeZero (2 * k)]

lemma repair_block_ends_card (H : Finset ℕ) (h0 : 0 ∉ H) :
    (H.filter fun h => h + 1 ∉ H).card = blockCount H := by
  classical
  have he : (H.filter fun h => h + 1 ∈ H).image (fun h => h + 1) =
      H.filter (fun h => h - 1 ∈ H) := by
    ext x
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨h, ⟨hh, hs⟩, rfl⟩
      exact ⟨hs, by simpa using hh⟩
    · rintro ⟨hx, hp⟩
      have hx0 : x ≠ 0 := by intro he; subst x; exact h0 hx
      have hs : x - 1 + 1 = x := by omega
      exact ⟨x - 1, ⟨hp, by rwa [hs]⟩, hs⟩
  have hc := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ (fun a b hab => Nat.add_right_cancel hab)] at hc
  have h₁ := Finset.card_filter_add_card_filter_not (s := H) (fun h => h + 1 ∈ H)
  have h₂ := Finset.card_filter_add_card_filter_not (s := H) (fun h => h - 1 ∈ H)
  unfold blockCount
  omega

/-- The upper bound alone is sufficient for the high-distance exclusion. -/
lemma repair_boundary_one_le {H : Finset ℕ} (hH : H ⊆ range k) (h0 : 0 ∉ H) :
    boundary (swappedHoles k H) 1 ≤ 2 * blockCount H + 1 := by
  classical
  let E := H.filter fun h => h + 1 ∉ H
  let B := H.filter fun h => h - 1 ∉ H
  let S : Finset (ZMod (2 * k)) :=
    ({0} ∪ E.image (fun h => ((h + 1 : ℕ) : ZMod (2 * k)))) ∪
      B.image (fun h => ((k + h : ℕ) : ZMod (2 * k)))
  have hk : 0 < k := halfInterval_pos
  have hsub : ((swappedHoles k H).filter fun x => x - 1 ∉ swappedHoles k H) ⊆ S := by
    intro x hx
    obtain ⟨hxA, hxprev⟩ := mem_filter.mp hx
    by_cases hx0 : x.val = 0
    · have hxz : x = 0 := by rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]
      subst x
      simp [S]
    · have hpval : (x - 1).val = x.val - 1 := by
        simpa using (val_sub_natCast_of_le (x := x) (d := 1) (by omega) (by omega))
      rcases (repair_mem_swappedHoles hH x).mp hxA with ⟨hxk, hxH⟩ | ⟨hxk, hxH⟩
      · have hpH : x.val - 1 ∈ H := by
          by_contra hpH
          apply hxprev
          apply (repair_mem_swappedHoles hH _).mpr
          left
          rw [hpval]
          exact ⟨by omega, hpH⟩
        have hsucc : x.val - 1 + 1 = x.val := by omega
        apply mem_union.mpr
        left
        apply mem_union.mpr
        right
        apply mem_image.mpr
        refine ⟨x.val - 1, mem_filter.mpr ⟨hpH, ?_⟩, ?_⟩
        · simpa [hsucc] using hxH
        · rw [hsucc, ZMod.natCast_zmod_val]
      · have hxgt : k < x.val := by
          by_contra he
          have hxv : x.val - k = 0 := by omega
          exact h0 (by simpa [hxv] using hxH)
        have hpH : x.val - k - 1 ∉ H := by
          intro hpH
          apply hxprev
          apply (repair_mem_swappedHoles hH _).mpr
          right
          rw [hpval]
          refine ⟨by omega, ?_⟩
          simpa [show x.val - 1 - k = x.val - k - 1 by omega] using hpH
        apply mem_union.mpr
        right
        apply mem_image.mpr
        refine ⟨x.val - k, mem_filter.mpr ⟨hxH, hpH⟩, ?_⟩
        rw [show k + (x.val - k) = x.val by omega, ZMod.natCast_zmod_val]
  have hc := Finset.card_le_card hsub
  change boundary (swappedHoles k H) 1 ≤ S.card at hc
  have hu₁ := Finset.card_union_le ({0} : Finset (ZMod (2 * k)))
    (E.image fun h => ((h + 1 : ℕ) : ZMod (2 * k)))
  have hu₂ := Finset.card_union_le
    (({0} : Finset (ZMod (2 * k))) ∪ E.image (fun h => ((h + 1 : ℕ) : ZMod (2 * k))))
    (B.image fun h => ((k + h : ℕ) : ZMod (2 * k)))
  have he := Finset.card_image_le (s := E) (f := fun h => ((h + 1 : ℕ) : ZMod (2 * k)))
  have hb := Finset.card_image_le (s := B) (f := fun h => ((k + h : ℕ) : ZMod (2 * k)))
  have hE : E.card = blockCount H := repair_block_ends_card H h0
  have hB : B.card = blockCount H := rfl
  simp only [Finset.card_singleton] at hu₁
  change S.card ≤ _ at hu₂
  omega

lemma repair_support_subset {H : Finset ℕ} {M : ℕ}
    (hbound : ∀ h ∈ H, h ≤ M) (hMk : M < k) : H ⊆ range k := by
  intro h hh
  exact mem_range.mpr (lt_of_le_of_lt (hbound h hh) hMk)

lemma repair_tail_mem {H : Finset ℕ} {M x : ℕ}
    (hbound : ∀ h ∈ H, h ≤ M) (hMk : M < k)
    (hxM : M < x) (hxk : x < k) : (x : ZMod (2 * k)) ∈ swappedHoles k H := by
  apply (repair_mem_swappedHoles_nat (repair_support_subset hbound hMk) (by omega)).mpr
  left
  exact ⟨hxk, fun hx => Nat.not_lt_of_ge (hbound x hx) hxM⟩

lemma repair_long_run_start_iff {H : Finset ℕ} {M : ℕ}
    (h0 : 0 ∉ H) (hM : M ∈ H) (hbound : ∀ h ∈ H, h ≤ M)
    (hk : 2 * M + 4 ≤ k) (x : ZMod (2 * k)) :
    (∀ i < k - 1 - M, x + (i : ZMod (2 * k)) ∈ swappedHoles k H) ↔
      x = ((M + 1 : ℕ) : ZMod (2 * k)) := by
  have hMk : M < k := by omega
  have hH := repair_support_subset hbound hMk
  have hkn : k < 2 * k := by omega
  have hMnot : (M : ZMod (2 * k)) ∉ swappedHoles k H := by
    rw [repair_mem_swappedHoles_nat hH (by omega)]
    simp [hM, show ¬ k ≤ M by omega]
  have hknot : (k : ZMod (2 * k)) ∉ swappedHoles k H := by
    rw [repair_mem_swappedHoles_nat hH hkn]
    simp [h0]
  have hkMnot : ((k + M + 1 : ℕ) : ZMod (2 * k)) ∉ swappedHoles k H := by
    rw [repair_mem_swappedHoles_nat hH (by omega)]
    have hnot : M + 1 ∉ H := by intro hm; have := hbound _ hm; omega
    simp [show ¬ k + M + 1 < k by omega,
      show k + M + 1 - k = M + 1 by omega, hnot]
  constructor
  · intro hrun
    have hxA : x ∈ swappedHoles k H := by simpa using hrun 0 (by omega)
    have hit (t : ℕ) (hxt : x.val ≤ t) (ht : t - x.val < k - 1 - M) :
        (t : ZMod (2 * k)) ∈ swappedHoles k H := by
      have h := hrun (t - x.val) ht
      have he : x + ((t - x.val : ℕ) : ZMod (2 * k)) = (t : ZMod (2 * k)) := by
        conv_lhs => lhs; rw [← ZMod.natCast_zmod_val x]
        rw [← Nat.cast_add, Nat.add_sub_of_le hxt]
      rwa [he] at h
    rcases (repair_mem_swappedHoles hH x).mp hxA with ⟨hxk, hxH⟩ | ⟨hxk, hxH⟩
    · have hxM : M < x.val := by
        by_contra he
        exact hMnot (hit M (by omega) (by omega))
      have hxval : x.val = M + 1 := by
        by_contra he
        exact hknot (hit k (by omega) (by omega))
      rw [← ZMod.natCast_zmod_val x, hxval]
    · have hxbound := hbound (x.val - k) hxH
      exact False.elim (hkMnot (hit (k + M + 1) (by omega) (by omega)))
  · rintro rfl i hi
    rw [← Nat.cast_add]
    exact repair_tail_mem hbound hMk (by omega) (by omega)

lemma repair_translation_stabilizer {H : Finset ℕ} {M : ℕ}
    (h0 : 0 ∉ H) (hM : M ∈ H) (hbound : ∀ h ∈ H, h ≤ M)
    (hk : 2 * M + 4 ≤ k) (u : ZMod (2 * k))
    (hfix : (swappedHoles k H).image (fun x => x + u) = swappedHoles k H) : u = 0 := by
  let c : ZMod (2 * k) := ((M + 1 : ℕ) : ZMod (2 * k))
  have hc := (repair_long_run_start_iff h0 hM hbound hk c).mpr rfl
  have hu : ∀ i < k - 1 - M, (c + u) + (i : ZMod (2 * k)) ∈ swappedHoles k H := by
    intro i hi
    have hmem : (c + (i : ZMod (2 * k))) + u ∈ swappedHoles k H := by
      rw [← hfix]
      exact mem_image.mpr ⟨_, hc i hi, rfl⟩
    simpa only [add_assoc, add_comm, add_left_comm] using hmem
  have he := (repair_long_run_start_iff h0 hM hbound hk (c + u)).mp hu
  change c + u = c at he
  exact add_left_cancel (by simpa using he : c + u = c + 0)

lemma repair_reflection_parameter {H : Finset ℕ} {M : ℕ}
    (h0 : 0 ∉ H) (hM : M ∈ H) (hbound : ∀ h ∈ H, h ≤ M)
    (hk : 2 * M + 4 ≤ k) (u : ZMod (2 * k))
    (hfix : (swappedHoles k H).image (fun x => u - x) = swappedHoles k H) :
    u = ((k + M : ℕ) : ZMod (2 * k)) := by
  let c : ZMod (2 * k) := ((M + 1 : ℕ) : ZMod (2 * k))
  have hc := (repair_long_run_start_iff h0 hM hbound hk c).mpr rfl
  have hu : ∀ i < k - 1 - M,
      (u - ((k - 1 : ℕ) : ZMod (2 * k))) + (i : ZMod (2 * k)) ∈ swappedHoles k H := by
    intro i hi
    let j := (k - 1 - M) - 1 - i
    have hj : j < k - 1 - M := by dsimp [j]; omega
    have hmem : u - (c + (j : ZMod (2 * k))) ∈ swappedHoles k H := by
      rw [← hfix]
      exact mem_image.mpr ⟨_, hc j hj, rfl⟩
    have hnat : (M + 1) + j + i = k - 1 := by dsimp [j]; omega
    have he : c + (j : ZMod (2 * k)) + (i : ZMod (2 * k)) =
        ((k - 1 : ℕ) : ZMod (2 * k)) := by
      dsimp [c]
      rw [← Nat.cast_add, ← Nat.cast_add, hnat]
    have he' : (u - ((k - 1 : ℕ) : ZMod (2 * k))) + (i : ZMod (2 * k)) =
        u - (c + (j : ZMod (2 * k))) := by rw [← he]; abel
    rwa [he']
  have he := (repair_long_run_start_iff h0 hM hbound hk _).mp hu
  have he' := sub_eq_iff_eq_add.mp he
  rw [← Nat.cast_add, show M + 1 + (k - 1) = k + M from by omega] at he'
  exact he'

lemma repair_mem_reflectWithin {H : Finset ℕ} {M x : ℕ}
    (hbound : ∀ h ∈ H, h ≤ M) (hx : x ≤ M) :
    x ∈ reflectWithin M H ↔ M - x ∈ H := by
  simp only [reflectWithin, mem_image]
  constructor
  · rintro ⟨h, hh, he⟩
    have hb := hbound h hh
    have : M - x = h := by omega
    rwa [this]
  · intro hh
    exact ⟨M - x, hh, by omega⟩

lemma repair_reflectWithin_eq_iff {H : Finset ℕ} {M : ℕ}
    (hbound : ∀ h ∈ H, h ≤ M) :
    reflectWithin M H = Finset.Icc 0 M \ H ↔
      ∀ x ≤ M, (x ∉ H ↔ M - x ∈ H) := by
  constructor
  · intro he x hx
    have hm := repair_mem_reflectWithin hbound hx
    rw [he] at hm
    simpa only [mem_sdiff, mem_Icc, Nat.zero_le, hx, and_self, true_and] using hm
  · intro h
    ext x
    by_cases hx : x ≤ M
    · rw [repair_mem_reflectWithin hbound hx]
      simp only [mem_sdiff, mem_Icc, Nat.zero_le, hx, and_self, true_and]
      exact (h x hx).symm
    · have hn : x ∉ reflectWithin M H := by
        rintro hm
        obtain ⟨h, hh, he⟩ := mem_image.mp hm
        have : M - h ≤ M := Nat.sub_le _ _
        omega
      simp [hn, hx]

lemma repair_reflection_iff {H : Finset ℕ} {M : ℕ}
    (hbound : ∀ h ∈ H, h ≤ M) (hMk : M < k) :
    (swappedHoles k H).image (fun x => ((k + M : ℕ) : ZMod (2 * k)) - x) =
        swappedHoles k H ↔
      reflectWithin M H = Finset.Icc 0 M \ H := by
  have hH := repair_support_subset hbound hMk
  have hkM : k + M < 2 * k := by omega
  constructor
  · intro hfix
    apply (repair_reflectWithin_eq_iff hbound).mpr
    intro i hi
    let u : ZMod (2 * k) := ((k + M : ℕ) : ZMod (2 * k))
    have hm : u - (i : ZMod (2 * k)) ∈ swappedHoles k H ↔
        (i : ZMod (2 * k)) ∈ swappedHoles k H := by
      constructor
      · intro hmem
        have hh : u - (u - (i : ZMod (2 * k))) ∈ swappedHoles k H := by
          rw [← hfix]
          exact mem_image.mpr ⟨_, hmem, rfl⟩
        simpa using hh
      · intro hmem
        rw [← hfix]
        exact mem_image.mpr ⟨_, hmem, rfl⟩
    have he : u - (i : ZMod (2 * k)) = ((k + (M - i) : ℕ) : ZMod (2 * k)) := by
      dsimp [u]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hi]
      ring
    rw [he, repair_mem_swappedHoles_nat hH (by omega),
      repair_mem_swappedHoles_nat hH (by omega)] at hm
    simpa only [show ¬ k + (M - i) < k by omega, show k ≤ k + (M - i) by omega,
      show k + (M - i) - k = M - i by omega,
      show i < k by omega, show ¬ k ≤ i by omega,
      false_and, true_and, false_or, or_false] using hm.symm
  · intro href
    have hlocal := (repair_reflectWithin_eq_iff hbound).mp href
    apply image_reflection_eq_of_mem_iff
    intro x
    rw [repair_mem_swappedHoles hH, repair_mem_swappedHoles hH]
    have hx2 := ZMod.val_lt x
    by_cases hxle : x.val ≤ k + M
    · rw [val_natCast_sub_of_le hkM hxle]
      by_cases hxM : x.val ≤ M
      · have hysub : k + M - x.val - k = M - x.val := by omega
        simp only [show ¬ k + M - x.val < k by omega,
          show k ≤ k + M - x.val by omega, hysub,
          show x.val < k by omega, show ¬ k ≤ x.val by omega,
          false_and, true_and, false_or, or_false]
        exact (hlocal x.val hxM).symm
      · by_cases hxk : x.val < k
        · have hxH : x.val ∉ H := by intro hh; have := hbound _ hh; omega
          have hyH : k + M - x.val ∉ H := by intro hh; have := hbound _ hh; omega
          simp [hxk, hxH, hyH, show k + M - x.val < k by omega,
            show ¬ k ≤ k + M - x.val by omega, show ¬ k ≤ x.val by omega]
        · have hy : k + M - x.val = M - (x.val - k) := by omega
          simp only [show k + M - x.val < k by omega,
            show ¬ k ≤ k + M - x.val by omega, hxk, show k ≤ x.val by omega,
            false_and, true_and, false_or, or_false]
          rw [hy]
          have hr := not_congr (hlocal (x.val - k) (by omega))
          simpa only [not_not] using hr.symm
    · rw [val_natCast_sub_of_lt hkM (by omega)]
      have hxH : x.val - k ∉ H := by intro hh; have := hbound _ hh; omega
      have hyH : (k + M + (2 * k - x.val)) - k ∉ H := by
        intro hh
        have := hbound _ hh
        omega
      simp [hxH, hyH, show ¬ x.val < k by omega,
        show ¬ k + M + (2 * k - x.val) < k by omega]

lemma repair_not_mid_stabilizer {H : Finset ℕ} {M s : ℕ}
    (hbound : ∀ h ∈ H, h ≤ M) (hk : 2 * M + 4 ≤ k)
    (hs : 3 ≤ s) (hsL : s ≤ k - 1 - M)
    (v : (ZMod (2 * k))ˣ) (u : ZMod (2 * k))
    (hv : (v : ZMod (2 * k)) = (s : ZMod (2 * k)) ∨
      (v : ZMod (2 * k)) = -(s : ZMod (2 * k)))
    (hfix : (swappedHoles k H).image (fun x => (v : ZMod (2 * k)) * x + u) =
      swappedHoles k H) : False := by
  have hMk : M < k := by omega
  have hH := repair_support_subset hbound hMk
  let c : ZMod (2 * k) := ((M + 1 : ℕ) : ZMod (2 * k))
  have hc (i : ℕ) (hi : i < k - 1 - M) : c + (i : ZMod (2 * k)) ∈ swappedHoles k H := by
    dsimp [c]
    rw [← Nat.cast_add]
    exact repair_tail_mem hbound hMk (by omega) (by omega)
  have hr := repair_shifted_interval_rep (n := 2 * k)
    (show 0 < k - 1 - M by omega) (show 0 < s by omega) hsL
    (repair_finite_support_coverage_bound hk hs) c ((k : ZMod (2 * k)) + u)
  have hex : ∃ a ∈ swappedHoles k H, ∃ b ∈ swappedHoles k H,
      a - (v : ZMod (2 * k)) * b = (k : ZMod (2 * k)) + u := by
    rcases hv with hv | hv
    · obtain ⟨i, hi, j, hj, he⟩ := hr.2
      exact ⟨_, hc i hi, _, hc j hj, by simpa only [hv] using he⟩
    · obtain ⟨i, hi, j, hj, he⟩ := hr.1
      exact ⟨_, hc i hi, _, hc j hj, by simpa only [hv, neg_mul, sub_neg_eq_add] using he⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hex
  have hvb : (v : ZMod (2 * k)) * b + u ∈ swappedHoles k H := by
    rw [← hfix]
    exact mem_image.mpr ⟨b, hb, rfl⟩
  have hcomp : a ∈ (swappedHoles k H)ᶜ := by
    rw [comp_swappedHoles_eq_shift H hH]
    apply mem_image.mpr
    exact ⟨_, hvb, by linear_combination -hab⟩
  exact (mem_compl.mp hcomp) ha

lemma repair_multiplier_eq_one_or_neg_one {H : Finset ℕ} {M : ℕ}
    (h0 : 0 ∉ H) (hbound : ∀ h ∈ H, h ≤ M)
    (hk : 2 * M + 4 ≤ k)
    (hthreshold : M + 2 * H.card + 2 * blockCount H + 2 ≤ k)
    (v : (ZMod (2 * k))ˣ) (u : ZMod (2 * k))
    (hfix : (swappedHoles k H).image (fun x => (v : ZMod (2 * k)) * x + u) =
      swappedHoles k H) : v = 1 ∨ v = -1 := by
  have hH := repair_support_subset hbound (show M < k by omega)
  let s := circularDist (v : ZMod (2 * k))
  have hsle : s ≤ k := by
    dsimp [s, circularDist]
    rw [ZMod.valMinAbs_natAbs_eq_min]
    have := ZMod.val_lt (v : ZMod (2 * k))
    omega
  have hsign : (v : ZMod (2 * k)) = (s : ZMod (2 * k)) ∨
      (v : ZMod (2 * k)) = -(s : ZMod (2 * k)) :=
    (circularDist_eq_natCast_iff hsle _).mp rfl
  have hk0 : (k : ZMod (2 * k)) ≠ 0 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : k < 2 * k), ZMod.val_zero] at hv
    omega
  have htwok : (2 : ZMod (2 * k)) * (k : ZMod (2 * k)) = 0 := by
    have h := ZMod.natCast_self (2 * k)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have hs0 : s ≠ 0 := by
    intro he
    have hv0 : (v : ZMod (2 * k)) = 0 := by simpa [he] using hsign
    have hvk := unit_mul_k_eq_k v
    rw [hv0, zero_mul] at hvk
    exact hk0 hvk.symm
  have hs2 : s ≠ 2 := by
    intro he
    have hvk := unit_mul_k_eq_k v
    rcases hsign with hv | hv
    · rw [hv, he, Nat.cast_ofNat, htwok] at hvk
      exact hk0 hvk.symm
    · rw [hv, he, Nat.cast_ofNat, neg_mul, htwok, neg_zero] at hvk
      exact hk0 hvk.symm
  have hs1 : s = 1 := by
    by_contra he
    have hs3 : 3 ≤ s := by omega
    by_cases hlarge : k - M ≤ s
    · have hcut := repair_boundary_one_le hH h0
      have hunit := (ZModInstantiation.boundary_unit_mul (swappedHoles k H) v u hfix).1
      have hlower := (swappedHoles_boundary_circularDist hH (v : ZMod (2 * k))).2
      rw [hunit] at hlower
      change s ≤ boundary (swappedHoles k H) 1 + 2 * H.card at hlower
      omega
    · exact repair_not_mid_stabilizer hbound hk hs3 (by omega) v u hsign hfix
  rcases hsign with hv | hv
  · left
    apply Units.ext
    simpa [hs1] using hv
  · right
    apply Units.ext
    simpa [hs1] using hv

/-! **The arbitrary finite-support theorem.**  For `H ⊆ {1,...,M}` with
`M = max H` and `c = blockCount H`, the threshold
`k ≥ max(2M+4, M+2|H|+2c+2)` guarantees

  IsSumsetProperty (A_H) ↔ M - H ≠ {0,...,M} \ H.

The proof uses interval coverage for `3 ≤ ‖v‖ ≤ k-1-M` (including the
boundary case `s = L`), boundary estimates in the middle range, and the
unique longest run to identify translations and reflection axes. -/

/-- Corrected domain: the hole set consists of strictly interior positions. -/
theorem finite_support_sumsetProperty
    (k M : ℕ) [NeZero (2 * k)] (H : Finset ℕ)
    (h0 : 0 ∉ H) (hM : M ∈ H) (hbound : ∀ h ∈ H, h ≤ M)
    (hthresh : max (2 * M + 4)
        (M + 2 * H.card + 2 * blockCount H + 2) ≤ k) :
    IsSumsetProperty (swappedHoles k H) ↔
      reflectWithin M H ≠ (Finset.Icc 0 M) \ H := by
  have hk := (max_le_iff.mp hthresh).1
  have hthreshold := (max_le_iff.mp hthresh).2
  have hMk : M < k := by omega
  constructor
  · intro hprop href
    have hfix := (repair_reflection_iff hbound hMk).mpr href
    have hmiss : ((k + M : ℕ) : ZMod (2 * k)) ∉
        sumset (swappedHoles k H)
          ((Finset.univ \ swappedHoles k H).image
            (ZModInstantiation.mulUnitAddEquiv (1 : (ZMod (2 * k))ˣ))) := by
      apply (missing_iff_affine_stabilizer _ _ rfl
        (ZModInstantiation.mulUnitAddEquiv (1 : (ZMod (2 * k))ˣ)) _).mpr
      simpa [ZModInstantiation.mulUnitAddEquiv] using hfix
    have hbad := ((hprop 1 ((k + M : ℕ) : ZMod (2 * k))).mp hmiss).1
    exact unit_one_ne_neg_one (by omega) hbad
  · intro href
    apply isSumsetProperty_of_affine_rigid
    intro v u hfix
    rcases repair_multiplier_eq_one_or_neg_one h0 hbound hk hthreshold v u hfix with hv | hv
    · subst v
      refine ⟨rfl, ?_⟩
      apply repair_translation_stabilizer h0 hM hbound hk u
      simpa using hfix
    · subst v
      exfalso
      have hreflection : (swappedHoles k H).image (fun x => u - x) = swappedHoles k H := by
        simpa only [Units.val_neg, Units.val_one, neg_one_mul, sub_eq_add_neg, add_comm] using hfix
      have hu := repair_reflection_parameter h0 hM hbound hk u hreflection
      rw [hu] at hreflection
      exact href ((repair_reflection_iff hbound hMk).mp hreflection)

end PuncturedIntervalSumsets


/-!
# Chapter 15. Exact boundary equality via block witnesses

*Source module: `PuncturedIntervalBoundaryEquality.lean`.*

For an interior hole set `H ⊆ {1,...,k-2}` with `c = blockCount H` maximal
contiguous blocks, the boundary cut at `1` equals `2c+1`.  The upper bound
comes from Chapter 14.  For the lower bound we exhibit the `2c+1` distinct
starting points of the circular runs of `A_H`: the origin, the successors of
block ends in the lower half, and the shifted block starts in the upper half.
-/


/-!
# m6: exact boundary-cut equality for antipodal swapped-hole sets

This file proves the equality form of the paper's circular-run count:
if `H ⊆ {1,...,k-2}` and `H` has `c = blockCount H` maximal contiguous
blocks, then
`boundary (swappedHoles k H) 1 = 2 * blockCount H + 1`.

The existing `repair_boundary_one_le` gives the upper bound.  We prove the
reverse inequality by exhibiting the `2c+1` distinct starting points of the
circular runs inside the boundary filter.
-/

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

open Finset
open scoped BigOperators

namespace PuncturedIntervalSumsets

variable {k : ℕ} [NeZero (2 * k)]

/-- Auxiliary: `-1` has natural representative `2k-1`. -/
private lemma m6_neg_one_val : (-1 : ZMod (2 * k)).val = 2 * k - 1 := by
  have hk : 0 < k := by have := NeZero.pos (2 * k); omega
  have h := val_sub_natCast_of_lt (k := k) (x := 0) (d := 1)
    (by omega) (by omega) (by simp)
  simp only [Nat.cast_one] at h
  simpa using h

/-- Exact circular-run count: for an interior hole set `H ⊆ {1,...,k-2}`
with `c` maximal contiguous blocks, the boundary cut at `1` is `2c+1`. -/
theorem m6_boundary_swappedHoles_eq_two_mul_blockCount_add_one
    {H : Finset ℕ} (hH : H ⊆ range k) (h0 : 0 ∉ H) (hlast : k - 1 ∉ H) :
    boundary (swappedHoles k H) 1 = 2 * blockCount H + 1 := by
  classical
  have hk : 0 < k := halfInterval_pos
  let E := H.filter fun h => h + 1 ∉ H
  let B := H.filter fun h => h - 1 ∉ H
  let f : ℕ → ZMod (2 * k) := fun h => ((h + 1 : ℕ) : ZMod (2 * k))
  let g : ℕ → ZMod (2 * k) := fun h => ((k + h : ℕ) : ZMod (2 * k))
  let S : Finset (ZMod (2 * k)) := ({0} ∪ E.image f) ∪ B.image g
  -- Every element of `H` is at most `k-2`.
  have hltk : ∀ h ∈ H, h + 1 < k := by
    intro h hh
    have hlt := mem_range.mp (hH hh)
    have hne : h ≠ k - 1 := fun he => hlast (he ▸ hh)
    omega
  have hle : ∀ h ∈ H, h ≤ k - 2 := by
    intro h hh
    have := hltk h hh
    omega
  -- Basic membership fact for elements `< 2k`.
  have hmemA : ∀ x : ℕ, x < 2 * k →
      ((x : ZMod (2 * k)) ∈ swappedHoles k H ↔
        (x < k ∧ x ∉ H) ∨ (k ≤ x ∧ x - k ∈ H)) := by
    intro x hx
    exact repair_mem_swappedHoles_nat hH hx
  -- `S` is contained in the boundary filter.
  have hSsub : S ⊆ (swappedHoles k H).filter fun x => x - 1 ∉ swappedHoles k H := by
    intro x hx
    dsimp only [S] at hx
    simp only [mem_union, mem_singleton] at hx
    rcases hx with (hx0 | hxE) | hxB
    · -- x = 0 is the start of the long run in the first half.
      subst x
      apply mem_filter.mpr
      constructor
      · have h0A : (0 : ZMod (2 * k)) ∈ swappedHoles k H := by
          simpa using (hmemA 0 (by omega)).mpr (Or.inl ⟨hk, h0⟩)
        exact h0A
      · intro hprev
        have hsub : (0 : ZMod (2 * k)) - 1 = (-1 : ZMod (2 * k)) := by abel
        have hneg_eq : ((2 * k - 1 : ℕ) : ZMod (2 * k)) = (-1 : ZMod (2 * k)) := by
          rw [← m6_neg_one_val, ZMod.natCast_zmod_val]
        rw [hsub, ← hneg_eq, hmemA (2 * k - 1) (by omega)] at hprev
        rcases hprev with ⟨hlt, _⟩ | ⟨_, hKH⟩
        · omega
        · have heq : 2 * k - 1 - k = k - 1 := by omega
          rw [heq] at hKH
          exact hlast hKH
    · -- x = h+1 where h is a block end of H.
      rcases mem_image.mp hxE with ⟨h, hhE, rfl⟩
      obtain ⟨hhH, hsucc⟩ := mem_filter.mp hhE
      have hhlt := hltk h hhH
      have hhle := hle h hhH
      apply mem_filter.mpr
      constructor
      · rw [hmemA (h + 1) (by omega)]
        left
        exact ⟨hhlt, hsucc⟩
      · intro hprev
        have hsub : ((h + 1 : ℕ) : ZMod (2 * k)) - 1 = (h : ZMod (2 * k)) := by
          push_cast
          ring
        rw [hsub, hmemA h (by omega)] at hprev
        rcases hprev with ⟨_, hnot⟩ | ⟨hk_le, _⟩
        · exact hnot hhH
        · omega
    · -- x = k+h where h is a block start of H.
      rcases mem_image.mp hxB with ⟨h, hhB, rfl⟩
      obtain ⟨hhH, hpred⟩ := mem_filter.mp hhB
      have hhle := hle h hhH
      have hh1 : 1 ≤ h := by
        have : h ≠ 0 := fun he => h0 (he ▸ hhH)
        omega
      apply mem_filter.mpr
      constructor
      · rw [hmemA (k + h) (by omega)]
        right
        exact ⟨by omega, by simpa using hhH⟩
      · intro hprev
        have hsub : ((k + h : ℕ) : ZMod (2 * k)) - 1 =
            ((k + (h - 1) : ℕ) : ZMod (2 * k)) := by
          have hnat : k + h - 1 = k + (h - 1) := by omega
          rw [← hnat, Nat.cast_sub (by omega : 1 ≤ k + h)]
          push_cast
          ring
        rw [hsub, hmemA (k + (h - 1)) (by omega)] at hprev
        rcases hprev with ⟨hlt, _⟩ | ⟨_, hKH⟩
        · omega
        · have heq : k + (h - 1) - k = h - 1 := by omega
          rw [heq] at hKH
          exact hpred hKH
  -- Cardinality of `S` is `1 + |E| + |B| = 1 + 2*blockCount H`.
  have hdisj0E : Disjoint ({0} : Finset (ZMod (2 * k))) (E.image f) := by
    rw [Finset.disjoint_left]
    intro x hx0 hxE
    rw [mem_singleton] at hx0
    subst x
    rcases mem_image.mp hxE with ⟨h, hhE, he⟩
    have hhH := (mem_filter.mp hhE).1
    have hhle := hle h hhH
    have hv := congrArg ZMod.val he
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : h + 1 < 2 * k)] at hv
    omega
  have hdisj0EB : Disjoint (({0} : Finset (ZMod (2 * k))) ∪ E.image f) (B.image g) := by
    rw [Finset.disjoint_left]
    intro x hx hxB
    rcases mem_image.mp hxB with ⟨h, hhB, he⟩
    subst x
    have hhH := (mem_filter.mp hhB).1
    have hhle := hle h hhH
    have hh1 : 1 ≤ h := by
      have : h ≠ 0 := fun he => h0 (he ▸ hhH)
      omega
    have hvalg : ((k + h : ℕ) : ZMod (2 * k)).val = k + h :=
      ZMod.val_natCast_of_lt (by omega)
    rw [mem_union, mem_singleton] at hx
    rcases hx with hx0 | hxE
    · have hv := congrArg ZMod.val hx0
      rw [ZMod.val_zero, hvalg] at hv
      omega
    · rcases mem_image.mp hxE with ⟨h', hhE, he'⟩
      have hh'H := (mem_filter.mp hhE).1
      have hh'le := hle h' hh'H
      have hv := congrArg ZMod.val he'
      rw [ZMod.val_natCast_of_lt (by omega : k + h < 2 * k),
        ZMod.val_natCast_of_lt (by omega : h' + 1 < 2 * k)] at hv
      omega
  have hcardf : (E.image f).card = E.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    have haH : a ∈ H := (mem_filter.mp ha).1
    have hbH : b ∈ H := (mem_filter.mp hb).1
    have ha' : a + 1 < 2 * k := by have := hle a haH; omega
    have hb' : b + 1 < 2 * k := by have := hle b hbH; omega
    have hv := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv
    omega
  have hcardg : (B.image g).card = B.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    have haH : a ∈ H := (mem_filter.mp ha).1
    have hbH : b ∈ H := (mem_filter.mp hb).1
    have ha' : k + a < 2 * k := by have := hle a haH; omega
    have hb' : k + b < 2 * k := by have := hle b hbH; omega
    have hv := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv
    omega
  have hEcard : E.card = blockCount H := repair_block_ends_card H h0
  have hBcard : B.card = blockCount H := rfl
  have hScard : S.card = 2 * blockCount H + 1 := by
    change (({0} : Finset (ZMod (2 * k))) ∪ E.image f ∪ B.image g).card = _
    rw [card_union_of_disjoint hdisj0EB, card_union_of_disjoint hdisj0E,
      hcardf, hcardg, hEcard, hBcard, card_singleton]
    omega
  have hboundary_ge : S.card ≤ boundary (swappedHoles k H) 1 := by
    have h := card_le_card hSsub
    simpa [boundary] using h
  have hboundary_le := repair_boundary_one_le (k := k) hH h0
  omega

/-! The interior-domain form `H ⊆ {1,...,k-2}` follows by extracting
`0 ∉ H` and `k-1 ∉ H` from the interval bounds. -/

/-- Corollary in the paper's interior-domain form `H ⊆ {1,...,k-2}`. -/
theorem m6_boundary_swappedHoles_eq_two_mul_blockCount_add_one_of_Icc
    {H : Finset ℕ} (hH : H ⊆ Finset.Icc 1 (k - 2)) :
    boundary (swappedHoles k H) 1 = 2 * blockCount H + 1 := by
  have hk : 0 < k := halfInterval_pos
  have hHrange : H ⊆ range k := by
    intro h hh
    have hb := (mem_Icc.mp (hH hh)).2
    rw [mem_range]
    omega
  have h0 : 0 ∉ H := by
    intro hh
    have hb := (mem_Icc.mp (hH hh)).1
    omega
  have hlast : k - 1 ∉ H := by
    intro hh
    have hb1 := (mem_Icc.mp (hH hh)).1
    have hb2 := (mem_Icc.mp (hH hh)).2
    omega
  exact m6_boundary_swappedHoles_eq_two_mul_blockCount_add_one hHrange h0 hlast

end PuncturedIntervalSumsets


/-!
# Chapter 16. Exact boundary formula for one swapped hole

*Source module: `PuncturedIntervalSingleHole.lean`.*

For `H = {h}` with `1 ≤ h ≤ (k-1)/2`, the boundary cut of `A_{h}` has the
three-range formula

  ∂_{A_{h}}(d) = d+2  (1 ≤ d ≤ h),
                  d    (h+1 ≤ d ≤ k-1-h),
                  d-2  (k-h ≤ d ≤ k-1).

The chapter proves this formula and uses the special value `∂_{A_{2}}(1)=3`,
together with the analysis of boundary cuts equal to `3`, to show that the
affine stabilizer of `A_{2}` is trivial for every `k ≥ 8`.
-/


set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

open Finset
open scoped symmDiff

namespace PuncturedIntervalSumsets

section SingleHole

variable {k : ℕ} [NeZero (2 * k)]

/-- First range of the exact one-hole boundary formula: `1 ≤ d ≤ h`. -/
lemma boundary_swappedHoles_singleton_of_le {h d : ℕ}
    (hh : 1 ≤ h) (hhK : 2 * h < k) (hd : 1 ≤ d) (hhd : d ≤ h) :
    boundary (swappedHoles k {h}) (d : ZMod (2 * k)) = d + 2 := by
  classical
  have hH : ({h} : Finset ℕ) ⊆ range k := by
    simp only [singleton_subset_iff, mem_range]
    omega
  let S : Finset ℕ := range d ∪ {h + d, h + k}
  have hS : S ⊆ range (2 * k) := by
    intro i hi
    simp only [S, mem_union, mem_range, mem_insert, mem_singleton] at hi ⊢
    rcases hi with hi | hi | hi <;> omega
  have hset : (swappedHoles k {h}).filter
      (fun a => a - (d : ZMod (2 * k)) ∉ swappedHoles k {h}) =
      S.image (fun i : ℕ => (i : ZMod (2 * k))) := by
    ext x
    have hAx := mem_swappedHoles_singleton (k := k) (h := h) (x := x) (by omega)
    have hAsub := mem_swappedHoles_singleton (k := k) (h := h)
      (x := x - (d : ZMod (2 * k))) (by omega)
    rw [mem_filter, mem_image_natCast hS, hAx]
    by_cases hdx : d ≤ x.val
    · have hsub := val_sub_natCast_of_le (x := x) (d := d) (by omega) hdx
      rw [hsub] at hAsub
      rw [hAsub]
      simp only [S, mem_union, mem_range, mem_insert, mem_singleton]
      have hx2 := ZMod.val_lt x
      omega
    · have hxd : x.val < d := by omega
      have hsub := val_sub_natCast_of_lt (x := x) (d := d) (by omega) (by omega) hxd
      rw [hsub] at hAsub
      rw [hAsub]
      simp only [S, mem_union, mem_range, mem_insert, mem_singleton]
      have hx2 := ZMod.val_lt x
      omega
  rw [boundary, hset, card_image_natCast hS]
  have hdisj : Disjoint (range d) {h + d, h + k} := by
    rw [Finset.disjoint_left]
    intro i hi hip
    simp only [mem_range] at hi
    simp only [mem_insert, mem_singleton] at hip
    rcases hip with rfl | rfl <;> omega
  change (range d ∪ {h + d, h + k}).card = d + 2
  rw [card_union_of_disjoint hdisj]
  have hne : h + d ≠ h + k := by omega
  rw [card_range, card_pair hne]

/-- Middle range of the exact one-hole boundary formula: `h < d` and `d + h < k`. -/
lemma boundary_swappedHoles_singleton_of_middle {h d : ℕ}
    (hh : 1 ≤ h) (hhK : 2 * h < k) (hd : 1 ≤ d) (hhd : h < d)
    (hdK : d + h < k) :
    boundary (swappedHoles k {h}) (d : ZMod (2 * k)) = d := by
  classical
  let S : Finset ℕ := (range d \ {h}) ∪ {h + d}
  have hS : S ⊆ range (2 * k) := by
    intro i hi
    simp only [S, mem_union, mem_sdiff, mem_range, mem_singleton] at hi ⊢
    rcases hi with ⟨hi, _⟩ | hi <;> omega
  have hset : (swappedHoles k {h}).filter
      (fun a => a - (d : ZMod (2 * k)) ∉ swappedHoles k {h}) =
      S.image (fun i : ℕ => (i : ZMod (2 * k))) := by
    ext x
    have hAx := mem_swappedHoles_singleton (k := k) (h := h) (x := x) (by omega)
    have hAsub := mem_swappedHoles_singleton (k := k) (h := h)
      (x := x - (d : ZMod (2 * k))) (by omega)
    rw [mem_filter, mem_image_natCast hS, hAx]
    by_cases hdx : d ≤ x.val
    · have hsub := val_sub_natCast_of_le (x := x) (d := d) (by omega) hdx
      rw [hsub] at hAsub
      rw [hAsub]
      simp only [S, mem_union, mem_sdiff, mem_range, mem_singleton]
      have hx2 := ZMod.val_lt x
      omega
    · have hxd : x.val < d := by omega
      have hsub := val_sub_natCast_of_lt (x := x) (d := d) (by omega) (by omega) hxd
      rw [hsub] at hAsub
      rw [hAsub]
      simp only [S, mem_union, mem_sdiff, mem_range, mem_singleton]
      have hx2 := ZMod.val_lt x
      omega
  rw [boundary, hset, card_image_natCast hS]
  have hsub : {h} ⊆ range d := by
    simp only [singleton_subset_iff, mem_range]
    omega
  have hcard : (range d \ {h}).card = d - 1 := by
    rw [card_sdiff_of_subset hsub]
    simp
  have hdisj : Disjoint (range d \ {h}) {h + d} := by
    rw [Finset.disjoint_left]
    intro i hi hip
    simp only [mem_sdiff, mem_range] at hi
    simp only [mem_singleton] at hip
    subst i
    omega
  change ((range d \ {h}) ∪ {h + d}).card = d
  rw [card_union_of_disjoint hdisj, hcard, card_singleton]
  omega

/-- Last range of the exact one-hole boundary formula: `k-h ≤ d < k`. -/
lemma boundary_swappedHoles_singleton_of_last {h d : ℕ}
    (hh : 1 ≤ h) (hhK : 2 * h < k) (hd : 1 ≤ d) (hdK : d < k)
    (hdk : k - h ≤ d) :
    boundary (swappedHoles k {h}) (d : ZMod (2 * k)) = d - 2 := by
  classical
  let S : Finset ℕ := range d \ {h, d + h - k}
  have hS : S ⊆ range (2 * k) := by
    intro i hi
    simp only [S, mem_sdiff, mem_range] at hi ⊢
    omega
  have hset : (swappedHoles k {h}).filter
      (fun a => a - (d : ZMod (2 * k)) ∉ swappedHoles k {h}) =
      S.image (fun i : ℕ => (i : ZMod (2 * k))) := by
    ext x
    have hAx := mem_swappedHoles_singleton (k := k) (h := h) (x := x) (by omega)
    have hAsub := mem_swappedHoles_singleton (k := k) (h := h)
      (x := x - (d : ZMod (2 * k))) (by omega)
    rw [mem_filter, mem_image_natCast hS, hAx]
    by_cases hdx : d ≤ x.val
    · have hsub := val_sub_natCast_of_le (x := x) (d := d) (by omega) hdx
      rw [hsub] at hAsub
      rw [hAsub]
      simp only [S, mem_sdiff, mem_range, mem_insert, mem_singleton]
      have hx2 := ZMod.val_lt x
      omega
    · have hxd : x.val < d := by omega
      have hsub := val_sub_natCast_of_lt (x := x) (d := d) (by omega) (by omega) hxd
      rw [hsub] at hAsub
      rw [hAsub]
      simp only [S, mem_sdiff, mem_range, mem_insert, mem_singleton]
      have hx2 := ZMod.val_lt x
      omega
  rw [boundary, hset, card_image_natCast hS]
  have hne : h ≠ d + h - k := by omega
  have hsubset : {h, d + h - k} ⊆ range d := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact mem_range.mpr (by omega)
    · exact mem_range.mpr (by omega)
  change (range d \ {h, d + h - k}).card = d - 2
  rw [card_sdiff_of_subset hsubset, card_range, card_pair hne]

/-! **The single-hole boundary formula.**  The three preceding lemmas treat
the three ranges of the positive representative `d`, and this lemma
assembles them into the piecewise formula (eq:boundary-single). -/

/-- The complete one-hole formula at a positive representative `d < k`. -/
lemma boundary_swappedHoles_singleton_piecewise {h d : ℕ}
    (hh : 1 ≤ h) (hhK : 2 * h < k) (hd : 1 ≤ d) (hdK : d < k) :
    boundary (swappedHoles k {h}) (d : ZMod (2 * k)) =
      if d ≤ h then d + 2 else if d + h < k then d else d - 2 := by
  by_cases hle : d ≤ h
  · rw [if_pos hle]
    exact boundary_swappedHoles_singleton_of_le hh hhK hd hle
  · rw [if_neg hle]
    by_cases hmid : d + h < k
    · rw [if_pos hmid]
      exact boundary_swappedHoles_singleton_of_middle hh hhK hd (by omega) hmid
    · rw [if_neg hmid]
      exact boundary_swappedHoles_singleton_of_last hh hhK hd hdK (by omega)

/-- At the antipodal distance every element of a one-hole swapped set is cut. -/
lemma boundary_swappedHoles_singleton_antipodal {h : ℕ} (hh : h < k) :
    boundary (swappedHoles k {h}) (k : ZMod (2 * k)) = k := by
  classical
  have hset : (swappedHoles k {h}).filter
      (fun a => a - (k : ZMod (2 * k)) ∉ swappedHoles k {h}) = swappedHoles k {h} := by
    ext x
    have hAx := mem_swappedHoles_singleton (k := k) (h := h) (x := x) hh
    have hAsub := mem_swappedHoles_singleton (k := k) (h := h)
      (x := x - (k : ZMod (2 * k))) hh
    rw [mem_filter, hAx]
    by_cases hkx : k ≤ x.val
    · have hsub := val_sub_natCast_of_le (x := x) (d := k) (by omega) hkx
      rw [hsub] at hAsub
      rw [hAsub]
      have hx2 := ZMod.val_lt x
      omega
    · have hxk : x.val < k := by omega
      have hsub := val_sub_natCast_of_lt (x := x) (d := k)
        halfInterval_pos (by omega) hxk
      rw [hsub] at hAsub
      rw [hAsub]
      have hx2 := ZMod.val_lt x
      omega
  rw [boundary, hset]
  exact card_swappedHoles (k := k) (H := ({h} : Finset ℕ)) (by simpa using hh)

/-- The complete one-hole formula at a natural representative `0 ≤ d ≤ k`. -/
lemma boundary_swappedHoles_singleton_nat {h d : ℕ}
    (hh : 1 ≤ h) (hhK : 2 * h < k) (hd : d ≤ k) :
    boundary (swappedHoles k {h}) (d : ZMod (2 * k)) =
      if d = 0 then 0 else if d = k then k else
        if d ≤ h then d + 2 else if d + h < k then d else d - 2 := by
  by_cases hd0 : d = 0
  · subst d
    simp
  by_cases hdk : d = k
  · subst d
    rw [if_neg hd0, if_pos rfl]
    exact boundary_swappedHoles_singleton_antipodal (by omega)
  rw [if_neg hd0, if_neg hdk]
  exact boundary_swappedHoles_singleton_piecewise hh hhK (by omega) (by omega)

/-- The exact one-hole boundary-cut formula for an arbitrary residue. -/
lemma boundary_swappedHoles_singleton (d : ZMod (2 * k)) {h : ℕ}
    (hh : 1 ≤ h) (hhK : 2 * h < k) :
    boundary (swappedHoles k {h}) d =
      if circularDist d = 0 then 0 else if circularDist d = k then k else
        if circularDist d ≤ h then circularDist d + 2 else
          if circularDist d + h < k then circularDist d else circularDist d - 2 := by
  by_cases hd : d.val ≤ k
  · have hdist : circularDist d = d.val := by
      rw [circularDist, ZMod.valMinAbs_natAbs_eq_min, min_eq_left (by
        have := ZMod.val_lt d
        omega : d.val ≤ 2 * k - d.val)]
    have hbound : boundary (swappedHoles k {h}) d =
        boundary (swappedHoles k {h}) (d.val : ZMod (2 * k)) := by
      rw [ZMod.natCast_zmod_val]
    rw [hbound, hdist]
    exact boundary_swappedHoles_singleton_nat hh hhK (by omega)
  · have hd0 : d ≠ 0 := by
      intro h
      subst d
      simp at hd
    letI : NeZero d := ⟨hd0⟩
    have hneg : (-d).val = 2 * k - d.val := ZMod.val_neg_of_ne_zero d
    have hdist : circularDist d = 2 * k - d.val := by
      rw [circularDist, ZMod.valMinAbs_natAbs_eq_min, min_eq_right (by
        have := ZMod.val_lt d
        omega : 2 * k - d.val ≤ d.val)]
    have hbound : boundary (swappedHoles k {h}) d =
        boundary (swappedHoles k {h}) (-d) := (boundary_neg _ d).symm
    have hbound' : boundary (swappedHoles k {h}) (-d) =
        boundary (swappedHoles k {h}) ((-d).val : ZMod (2 * k)) := by
      rw [ZMod.natCast_zmod_val]
    rw [hbound, hbound', hneg, hdist]
    exact boundary_swappedHoles_singleton_nat hh hhK (by
      have := ZMod.val_lt d
      omega)

@[simp] lemma boundary_swappedHoles_singleton_one {h : ℕ}
    (hh : 1 ≤ h) (hhK : 2 * h < k) :
    boundary (swappedHoles k {h}) 1 = 3 := by
  have h := boundary_swappedHoles_singleton_of_le (k := k) (h := h) (d := 1)
    hh hhK (by omega) hh
  norm_num at h ⊢
  exact h

/-- A nontrivial affine stabilizer forces both unit distances to have cut size three. -/
lemma boundary_eq_three_of_affine_stabilizer {h : ℕ} (hh : 1 ≤ h) (hhK : 2 * h < k)
    (v : (ZMod (2 * k))ˣ) (u : ZMod (2 * k))
    (hA : (swappedHoles k {h}).image (fun x => (v : ZMod (2 * k)) * x + u) =
      swappedHoles k {h}) :
    boundary (swappedHoles k {h}) (v : ZMod (2 * k)) = 3 ∧
      boundary (swappedHoles k {h}) ((v⁻¹ : (ZMod (2 * k))ˣ) : ZMod (2 * k)) = 3 := by
  rcases ZModInstantiation.boundary_unit_mul (swappedHoles k {h}) v u hA with ⟨h₁, h₂⟩
  rw [boundary_swappedHoles_singleton_one hh hhK] at h₁ h₂
  exact ⟨h₁, h₂.symm⟩

/-- For the principal one-hole set with `k ≥ 8`, cut size three forces distance one or three. -/
lemma circularDist_eq_one_or_three_of_boundary_eq_three {d : ZMod (2 * k)}
    (hk : 8 ≤ k)
    (h : boundary (swappedHoles k {2}) d = 3) :
    circularDist d = 1 ∨ circularDist d = 3 := by
  rw [boundary_swappedHoles_singleton (k := k) d (h := 2) (by omega) (by omega)] at h
  have he := ZMod.natAbs_valMinAbs_le (n := 2 * k) d
  have hdiv : (2 * k) / 2 = k := by omega
  rw [hdiv] at he
  change circularDist d ≤ k at he
  split_ifs at h with h₀ h₁ h₂ h₃ <;> omega

/-- The two boundary equations exclude every unit other than `±1` when `k ≥ 8`. -/
lemma not_boundary_eq_three_pair_special {v : (ZMod (2 * k))ˣ}
    (hk : 8 ≤ k) (hv1 : v ≠ 1) (hvneg : v ≠ -1)
    (h₁ : boundary (swappedHoles k {2}) (v : ZMod (2 * k)) = 3)
    (h₂ : boundary (swappedHoles k {2})
      ((v⁻¹ : (ZMod (2 * k))ˣ) : ZMod (2 * k)) = 3) : False := by
  have dist_ne_one (w : (ZMod (2 * k))ˣ) (hw1 : w ≠ 1) (hwneg : w ≠ -1) :
      circularDist (w : ZMod (2 * k)) ≠ 1 := by
    intro h
    rcases (circularDist_eq_natCast_iff (k := k) (e := 1) (by omega)
      (w : ZMod (2 * k))).mp h with h | h
    · apply hw1
      apply Units.ext
      simpa using h
    · apply hwneg
      apply Units.ext
      simpa using h
  have hvinv1 : v⁻¹ ≠ 1 := by
    intro h
    apply hv1
    have h' := congrArg (fun w : (ZMod (2 * k))ˣ => w⁻¹) h
    simpa using h'
  have hvinvneg : v⁻¹ ≠ -1 := by
    intro h
    apply hvneg
    have h' := congrArg (fun w : (ZMod (2 * k))ˣ => w⁻¹) h
    simpa using h'
  have hv3 : circularDist (v : ZMod (2 * k)) = 3 := by
    rcases circularDist_eq_one_or_three_of_boundary_eq_three hk h₁ with h | h
    · exact (dist_ne_one v hv1 hvneg h).elim
    · exact h
  have hvi3 : circularDist ((v⁻¹ : (ZMod (2 * k))ˣ) : ZMod (2 * k)) = 3 := by
    rcases circularDist_eq_one_or_three_of_boundary_eq_three hk h₂ with h | h
    · exact (dist_ne_one v⁻¹ hvinv1 hvinvneg h).elim
    · exact h
  have hv := (circularDist_eq_natCast_iff (k := k) (e := 3) (by omega)
    (v : ZMod (2 * k))).mp hv3
  have hvi := (circularDist_eq_natCast_iff (k := k) (e := 3) (by omega)
    ((v⁻¹ : (ZMod (2 * k))ˣ) : ZMod (2 * k))).mp hvi3
  have hmul : (v : ZMod (2 * k)) *
      ((v⁻¹ : (ZMod (2 * k))ˣ) : ZMod (2 * k)) = 1 := by
    simpa using congrArg (fun w : (ZMod (2 * k))ˣ => (w : ZMod (2 * k))) v.mul_inv
  rcases hv with hv | hv <;> rcases hvi with hvi | hvi <;> rw [hv, hvi] at hmul
  · norm_num at hmul
    have h8 : (8 : ZMod (2 * k)) = 0 := by linear_combination hmul
    have hd : (2 * k : ℤ) ∣ (8 : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (8 : ℤ) (2 * k)).mp
      simpa using h8
    have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 8) hd
    omega
  · norm_num at hmul
    have h10 : (10 : ZMod (2 * k)) = 0 := by linear_combination -hmul
    have hd : (2 * k : ℤ) ∣ (10 : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (10 : ℤ) (2 * k)).mp
      simpa using h10
    have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 10) hd
    omega
  · norm_num at hmul
    have h10 : (10 : ZMod (2 * k)) = 0 := by linear_combination -hmul
    have hd : (2 * k : ℤ) ∣ (10 : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (10 : ℤ) (2 * k)).mp
      simpa using h10
    have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 10) hd
    omega
  · norm_num at hmul
    have h8 : (8 : ZMod (2 * k)) = 0 := by linear_combination hmul
    have hd : (2 * k : ℤ) ∣ (8 : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (8 : ℤ) (2 * k)).mp
      simpa using h8
    have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 8) hd
    omega

/-- For `k ≥ 8`, a stabilizer of the principal set has multiplier `±1`. -/
lemma multiplier_eq_one_or_neg_one_of_affine_stabilizer_special
    (hk : 8 ≤ k) (v : (ZMod (2 * k))ˣ) (u : ZMod (2 * k))
    (hA : (swappedHoles k {2}).image (fun x => (v : ZMod (2 * k)) * x + u) =
      swappedHoles k {2}) : v = 1 ∨ v = -1 := by
  by_cases hv1 : v = 1
  · exact Or.inl hv1
  by_cases hvneg : v = -1
  · exact Or.inr hvneg
  exfalso
  have h := boundary_eq_three_of_affine_stabilizer (k := k) (h := 2)
    (by omega) (by omega) v u hA
  exact not_boundary_eq_three_pair_special hk hv1 hvneg h.1 h.2

/-- The shifted hole is the unique isolated point of the principal set for `k ≥ 8`. -/
lemma isolated_swappedHoles_singleton_two_iff (hk : 8 ≤ k) (x : ZMod (2 * k)) :
    (x ∈ swappedHoles k {2} ∧ x - 1 ∉ swappedHoles k {2} ∧
      x + 1 ∉ swappedHoles k {2}) ↔ x = ((k + 2 : ℕ) : ZMod (2 * k)) := by
  have hP (y : ZMod (2 * k)) := mem_swappedHoles_singleton (k := k) (h := 2) (x := y) (by omega)
  have hright : x = ((k + 2 : ℕ) : ZMod (2 * k)) ↔ x.val = k + 2 := by
    constructor
    · intro h
      subst x
      exact ZMod.val_natCast_of_lt (by omega)
    · intro h
      rw [← ZMod.natCast_zmod_val x, h]
  rw [hright]
  by_cases hx0 : x.val = 0
  · have hsub := val_sub_natCast_of_lt (k := k) (x := x) (d := 1)
      (by omega) (by omega) (by omega)
    have hadd := val_add_natCast_of_lt (k := k) (x := x) (d := 1)
      (by omega) (by omega)
    simp only [Nat.cast_one] at hsub hadd
    rw [hP x, hP (x - 1), hP (x + 1), hsub, hadd]
    have hx2 := ZMod.val_lt x
    omega
  · have hx1 : 1 ≤ x.val := by omega
    by_cases hxlast : x.val + 1 < 2 * k
    · have hsub := val_sub_natCast_of_le (k := k) (x := x) (d := 1) (by omega) hx1
      have hadd := val_add_natCast_of_lt (k := k) (x := x) (d := 1) (by omega) hxlast
      simp only [Nat.cast_one] at hsub hadd
      rw [hP x, hP (x - 1), hP (x + 1), hsub, hadd]
      have hx2 := ZMod.val_lt x
      omega
    · have hsub := val_sub_natCast_of_le (k := k) (x := x) (d := 1) (by omega) hx1
      have hadd := val_add_natCast_of_le (k := k) (x := x) (d := 1) (by omega) (by omega)
      simp only [Nat.cast_one] at hsub hadd
      rw [hP x, hP (x - 1), hP (x + 1), hsub, hadd]
      have hx2 := ZMod.val_lt x
      omega

/-- A translation stabilizing the principal set for `k ≥ 8` is trivial. -/
lemma eq_zero_of_translation_stabilizer_special (hk : 8 ≤ k) (u : ZMod (2 * k))
    (hA : (swappedHoles k {2}).image (fun x => x + u) = swappedHoles k {2}) : u = 0 := by
  have htrans (x : ZMod (2 * k)) : x + u ∈ swappedHoles k {2} ↔ x ∈ swappedHoles k {2} := by
    constructor
    · intro h
      have h' : x + u ∈ (swappedHoles k {2}).image (fun y => y + u) := by
        rw [hA]
        exact h
      rcases mem_image.mp h' with ⟨z, hz, hzu⟩
      have hzx : z = x := add_right_cancel hzu
      rwa [hzx] at hz
    · intro hx
      rw [← hA]
      exact mem_image.mpr ⟨x, hx, rfl⟩
  let x : ZMod (2 * k) := ((k + 2 : ℕ) : ZMod (2 * k))
  have hxiso : x ∈ swappedHoles k {2} ∧ x - 1 ∉ swappedHoles k {2} ∧
      x + 1 ∉ swappedHoles k {2} := (isolated_swappedHoles_singleton_two_iff hk x).mpr rfl
  have hxuiso : x + u ∈ swappedHoles k {2} ∧ x + u - 1 ∉ swappedHoles k {2} ∧
      x + u + 1 ∉ swappedHoles k {2} := by
    refine ⟨(htrans x).mpr hxiso.1, ?_, ?_⟩
    · intro h
      apply hxiso.2.1
      apply (htrans (x - 1)).mp
      convert h using 1; abel
    · intro h
      apply hxiso.2.2
      apply (htrans (x + 1)).mp
      convert h using 1; abel
  have hfix := (isolated_swappedHoles_singleton_two_iff hk (x + u)).mp hxuiso
  change x + u = x at hfix
  have hfix' : x + u = x + 0 := by simpa using hfix
  exact add_left_cancel hfix'

/-- No reflection stabilizes the principal set for `k ≥ 8`. -/
lemma not_reflection_stabilizer_special (hk : 8 ≤ k) (u : ZMod (2 * k))
    (hA : (swappedHoles k {2}).image (fun x => u - x) = swappedHoles k {2}) : False := by
  have href (x : ZMod (2 * k)) : u - x ∈ swappedHoles k {2} ↔ x ∈ swappedHoles k {2} := by
    constructor
    · intro h
      have h' : u - x ∈ (swappedHoles k {2}).image (fun y => u - y) := by
        rw [hA]
        exact h
      rcases mem_image.mp h' with ⟨z, hz, hzu⟩
      have hzx : z = x := by linear_combination -hzu
      rwa [hzx] at hz
    · intro hx
      rw [← hA]
      exact mem_image.mpr ⟨x, hx, rfl⟩
  let x : ZMod (2 * k) := ((k + 2 : ℕ) : ZMod (2 * k))
  have hxiso : x ∈ swappedHoles k {2} ∧ x - 1 ∉ swappedHoles k {2} ∧
      x + 1 ∉ swappedHoles k {2} := (isolated_swappedHoles_singleton_two_iff hk x).mpr rfl
  have hfiso : u - x ∈ swappedHoles k {2} ∧ u - x - 1 ∉ swappedHoles k {2} ∧
      u - x + 1 ∉ swappedHoles k {2} := by
    refine ⟨(href x).mpr hxiso.1, ?_, ?_⟩
    · intro h
      apply hxiso.2.2
      apply (href (x + 1)).mp
      convert h using 1; abel
    · intro h
      apply hxiso.2.1
      apply (href (x - 1)).mp
      convert h using 1; abel
  have hfix : u - x = x := (isolated_swappedHoles_singleton_two_iff hk (u - x)).mp hfiso
  have hu' : u = x + x := by linear_combination hfix
  have hu : u = (4 : ZMod (2 * k)) := by
    calc
      u = x + x := hu'
      _ = (((k + 2) + (k + 2) : ℕ) : ZMod (2 * k)) := by
        change ((k + 2 : ℕ) : ZMod (2 * k)) + ((k + 2 : ℕ) : ZMod (2 * k)) = _
        exact (Nat.cast_add (k + 2) (k + 2)).symm
      _ = ((2 * k + 4 : ℕ) : ZMod (2 * k)) := by
        rw [show k + 2 + (k + 2) = 2 * k + 4 by omega]
      _ = (4 : ZMod (2 * k)) := by
        rw [Nat.cast_add, ZMod.natCast_self]
        simp
  have h5val : (5 : ZMod (2 * k)).val = 5 := by
    simpa using (ZMod.val_natCast_of_lt (n := 2 * k) (a := 5) (by omega))
  have hmem5 : (5 : ZMod (2 * k)) ∈ swappedHoles k {2} := by
    rw [mem_swappedHoles_singleton (k := k) (h := 2) (x := 5) (by omega), h5val]
    omega
  have hnegval : (-1 : ZMod (2 * k)).val = 2 * k - 1 := by
    have h := val_sub_natCast_of_lt (k := k) (x := 0) (d := 1)
      (by omega) (by omega) (by simp)
    simp only [Nat.cast_one] at h
    simpa using h
  have hnot : u - (5 : ZMod (2 * k)) ∉ swappedHoles k {2} := by
    rw [hu]
    have heq : (4 : ZMod (2 * k)) - 5 = -1 := by ring
    rw [heq, mem_swappedHoles_singleton (k := k) (h := 2) (x := -1) (by omega), hnegval]
    omega
  exact hnot ((href (5 : ZMod (2 * k))).mpr hmem5)

/-! **Affine rigidity of the principal set.**  For `k ≥ 8`, every affine
automorphism of `Z/2kZ` preserving `A_{2}` is the identity.  Since
`∂_{A_{2}}(1) = 3`, any nontrivial unit multiplier must have circular
distance `1` or `3`; the remaining translation and reflection cases are
excluded by run-length and direct arguments. -/

/-- Sharp affine rigidity of the principal one-hole set for every `k ≥ 8`. -/
lemma affine_stabilizer_special_eq_id (hk : 8 ≤ k) (v : (ZMod (2 * k))ˣ)
    (u : ZMod (2 * k))
    (hA : (swappedHoles k {2}).image (fun x => (v : ZMod (2 * k)) * x + u) =
      swappedHoles k {2}) : v = 1 ∧ u = 0 := by
  rcases multiplier_eq_one_or_neg_one_of_affine_stabilizer_special hk v u hA with hv | hv
  · subst v
    refine ⟨rfl, eq_zero_of_translation_stabilizer_special hk u ?_⟩
    simpa using hA
  · subst v
    have hA' : (swappedHoles k {2}).image
        (fun x => u - x) = swappedHoles k {2} := by
      simpa [sub_eq_add_neg, add_comm] using hA
    exact (not_reflection_stabilizer_special hk u hA').elim

end SingleHole

end PuncturedIntervalSumsets


/-!
# Chapter 17. The principal set A_{2}

*Source: remainder of `PuncturedIntervalSumsetProperty.lean`.*

The definition of the sumset property and the affine-rigidity criterion
were placed in Chapter 2.  This chapter uses them, together with the
single-hole boundary formula and rigidity of `A_{2}` from Chapter 16, to
prove that the principal set has the sumset property exactly for `k ≥ 8`;
the cases `k = 3,...,7` are checked by finite decision procedures.
-/

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

open Finset
open scoped symmDiff

namespace PuncturedIntervalSumsets

lemma sumset_eq_univ_of_isSumsetProperty {k : ℕ} [NeZero (2 * k)]
    {A : Finset (ZMod (2 * k))} (h : IsSumsetProperty A)
    (v : (ZMod (2 * k))ˣ) (hv : v ≠ -1) :
    sumset A ((univ \ A).image (ZModInstantiation.mulUnitAddEquiv v)) = univ := by
  ext u
  simp only [mem_univ, iff_true]
  by_contra hu
  exact hv ((h v u).mp hu).1

lemma sumset_eq_univ_sdiff_zero_of_isSumsetProperty {k : ℕ} [NeZero (2 * k)]
    {A : Finset (ZMod (2 * k))} (h : IsSumsetProperty A) :
    sumset A ((univ \ A).image
      (ZModInstantiation.mulUnitAddEquiv (-1 : (ZMod (2 * k))ˣ))) = univ \ {0} := by
  ext u
  simp only [mem_sdiff, mem_univ, true_and, mem_singleton]
  by_cases hu : u = 0
  · subst u
    have h0 := (h (-1) 0).mpr ⟨rfl, rfl⟩
    simp [h0]
  · have hmem : u ∈ sumset A ((univ \ A).image
        (ZModInstantiation.mulUnitAddEquiv (-1 : (ZMod (2 * k))ˣ))) := by
      by_contra hm
      exact hu ((h (-1) u).mp hm).2
    simp [hu, hmem]

lemma isSumsetProperty_special_of_eight_le {k : ℕ} [NeZero (2 * k)] (hk : 8 ≤ k) :
    IsSumsetProperty (swappedHoles k {2}) := by
  apply isSumsetProperty_of_affine_rigid
  intro v u hA
  exact affine_stabilizer_special_eq_id hk v u hA

lemma not_isSumsetProperty_special_three :
    ¬ IsSumsetProperty (swappedHoles 3 {2}) := by unfold IsSumsetProperty; decide

lemma not_isSumsetProperty_special_four :
    ¬ IsSumsetProperty (swappedHoles 4 {2}) := by unfold IsSumsetProperty; decide

lemma not_isSumsetProperty_special_five :
    ¬ IsSumsetProperty (swappedHoles 5 {2}) := by unfold IsSumsetProperty; decide

lemma not_isSumsetProperty_special_six :
    ¬ IsSumsetProperty (swappedHoles 6 {2}) := by unfold IsSumsetProperty; decide

lemma not_isSumsetProperty_special_seven :
    ¬ IsSumsetProperty (swappedHoles 7 {2}) := by unfold IsSumsetProperty; decide

lemma not_isSumsetProperty_special_small {k : ℕ} [NeZero (2 * k)]
    (hk₀ : 3 ≤ k) (hk₁ : k ≤ 7) : ¬ IsSumsetProperty (swappedHoles k {2}) := by
  interval_cases k
  · exact not_isSumsetProperty_special_three
  · exact not_isSumsetProperty_special_four
  · exact not_isSumsetProperty_special_five
  · exact not_isSumsetProperty_special_six
  · exact not_isSumsetProperty_special_seven

/-! The principal set has the sumset property exactly for `k ≥ 8`.  The
small cases `k = 3,...,7` are decided by `decide`; for `k ≥ 8` the affine
rigidity theorem supplies the hypothesis of `isSumsetProperty_of_affine_rigid`. -/

/-- The principal swapped-hole set has the sumset property exactly when `k ≥ 8`. -/
lemma isSumsetProperty_special_iff {k : ℕ} [NeZero (2 * k)] (hk : 3 ≤ k) :
    IsSumsetProperty (swappedHoles k {2}) ↔ 8 ≤ k := by
  constructor
  · intro h
    by_contra! hk8
    exact not_isSumsetProperty_special_small hk (by omega) h
  · intro hk8
    exact isSumsetProperty_special_of_eight_le hk8

end PuncturedIntervalSumsets


/-!
# Chapter 18. Complete classification for single swapped holes

*Source module: `PuncturedIntervalGeneral.lean`.*

This chapter formalises the complete classification: for `k ≥ 3` and
`1 ≤ h ≤ k-2`, the set `A_{h}` has the sumset property exactly when

  h ≠ 1,  h ≠ k-2,  2h+1 ≠ k,
  and (k,h) is not one of (6,2), (6,3), (7,2), (7,4).

Reflections and translations are treated first, then a possible boundary cut
equal to `3` for a multiplier `w ≠ ±1`.  The predicate `SingleHoleGood`
isolates the exceptions, the cases `k = 3,...,8` are decided finitely, and
the range `k ≥ 9` is handled by the general rigidity lemmas.
-/


set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false

open Finset
open scoped symmDiff

namespace PuncturedIntervalSumsets

section GeneralSingleHole

variable {k : ℕ} [NeZero (2 * k)]

lemma boundary_affine_image {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (e : G ≃+ G) (c d : G) :
    boundary (A.image fun x => e x + c) d = boundary A (e.symm d) := by
  classical
  calc
    boundary (A.image fun x => e x + c) d = boundary (A.image e) d := by
      have ht := boundary_translate (A.image e) c d
      rw [← ht]
      congr 1
      ext x
      simp [Finset.image_image, Function.comp_def, add_comm]
    _ = boundary A (e.symm d) := by
      have hd := boundary_dilate A e (e.symm d)
      simpa using hd

lemma mem_reflected_singleHole {h : ℕ} (hh₀ : 1 ≤ h) (hh₁ : h ≤ k - 2)
    (x : ZMod (2 * k)) :
    ((k - 1 : ℕ) : ZMod (2 * k)) - x ∈ swappedHoles k {k - 1 - h} ↔
      x ∈ swappedHoles k {h} := by
  have hP₁ := mem_swappedHoles_singleton (k := k) (h := k - 1 - h)
    (x := ((k - 1 : ℕ) : ZMod (2 * k)) - x) (by omega)
  have hP₂ := mem_swappedHoles_singleton (k := k) (h := h) (x := x) (by omega)
  rw [hP₁, hP₂]
  by_cases hx : x.val ≤ k - 1
  · have hval := val_natCast_sub_of_le (k := k) (c := k - 1) (x := x) (by omega) (by omega)
    rw [hval]
    have hx2 := ZMod.val_lt x
    omega
  · have hval := val_natCast_sub_of_lt (k := k) (c := k - 1) (x := x) (by omega) (by omega)
    rw [hval]
    have hx2 := ZMod.val_lt x
    omega

lemma reflected_singleHole {h : ℕ} (hh₀ : 1 ≤ h) (hh₁ : h ≤ k - 2) :
    (swappedHoles k {h}).image (fun x => ((k - 1 : ℕ) : ZMod (2 * k)) - x) =
      swappedHoles k {k - 1 - h} := by
  classical
  ext x
  rw [mem_image]
  have hR : ((k - 1 : ℕ) : ZMod (2 * k)) -
      (((k - 1 : ℕ) : ZMod (2 * k)) - x) = x := by abel
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_reflected_singleHole hh₀ hh₁ y).mpr hy
  · intro hx
    refine ⟨((k - 1 : ℕ) : ZMod (2 * k)) - x, ?_, hR⟩
    have h := mem_reflected_singleHole (k := k) hh₀ hh₁
      (((k - 1 : ℕ) : ZMod (2 * k)) - x)
    rw [hR] at h
    exact h.mp hx

lemma boundary_reflected_singleHole {h : ℕ} (hh₀ : 1 ≤ h) (hh₁ : h ≤ k - 2)
    (d : ZMod (2 * k)) :
    boundary (swappedHoles k {h}) d = boundary (swappedHoles k {k - 1 - h}) d := by
  have hb := boundary_affine_image (swappedHoles k {h}) (AddEquiv.neg (ZMod (2 * k)))
    ((k - 1 : ℕ) : ZMod (2 * k)) d
  have hfun : (fun x => (AddEquiv.neg (ZMod (2 * k))) x + ((k - 1 : ℕ) : ZMod (2 * k))) =
      (fun x => ((k - 1 : ℕ) : ZMod (2 * k)) - x) := by
    funext x
    simp only [AddEquiv.neg_apply, sub_eq_add_neg]
    abel
  rw [hfun, reflected_singleHole hh₀ hh₁] at hb
  change boundary (swappedHoles k {k - 1 - h}) d = boundary (swappedHoles k {h}) (-d) at hb
  rw [boundary_neg] at hb
  exact hb.symm

lemma isolated_swappedHoles_singleton_iff {h : ℕ} (hh : 2 ≤ h) (hhK : h ≤ k - 3)
    (x : ZMod (2 * k)) :
    (x ∈ swappedHoles k {h} ∧ x - 1 ∉ swappedHoles k {h} ∧
      x + 1 ∉ swappedHoles k {h}) ↔ x = ((k + h : ℕ) : ZMod (2 * k)) := by
  have hP (y : ZMod (2 * k)) := mem_swappedHoles_singleton (k := k) (h := h) (x := y) (by omega)
  have hright : x = ((k + h : ℕ) : ZMod (2 * k)) ↔ x.val = k + h := by
    constructor
    · intro h
      subst x
      exact ZMod.val_natCast_of_lt (by omega)
    · intro h
      rw [← ZMod.natCast_zmod_val x, h]
  rw [hright]
  by_cases hx0 : x.val = 0
  · have hsub := val_sub_natCast_of_lt (k := k) (x := x) (d := 1)
      (by omega) (by omega) (by omega)
    have hadd := val_add_natCast_of_lt (k := k) (x := x) (d := 1)
      (by omega) (by omega)
    simp only [Nat.cast_one] at hsub hadd
    rw [hP x, hP (x - 1), hP (x + 1), hsub, hadd]
    have hx2 := ZMod.val_lt x
    omega
  · have hx1 : 1 ≤ x.val := by omega
    by_cases hxlast : x.val + 1 < 2 * k
    · have hsub := val_sub_natCast_of_le (k := k) (x := x) (d := 1) (by omega) hx1
      have hadd := val_add_natCast_of_lt (k := k) (x := x) (d := 1) (by omega) hxlast
      simp only [Nat.cast_one] at hsub hadd
      rw [hP x, hP (x - 1), hP (x + 1), hsub, hadd]
      have hx2 := ZMod.val_lt x
      omega
    · have hsub := val_sub_natCast_of_le (k := k) (x := x) (d := 1) (by omega) hx1
      have hadd := val_add_natCast_of_le (k := k) (x := x) (d := 1) (by omega) (by omega)
      simp only [Nat.cast_one] at hsub hadd
      rw [hP x, hP (x - 1), hP (x + 1), hsub, hadd]
      have hx2 := ZMod.val_lt x
      omega

lemma eq_zero_of_translation_stabilizer_general {h : ℕ} (hh : 2 ≤ h) (hhK : h ≤ k - 3)
    (u : ZMod (2 * k))
    (hA : (swappedHoles k {h}).image (fun x => x + u) = swappedHoles k {h}) : u = 0 := by
  have htrans (x : ZMod (2 * k)) : x + u ∈ swappedHoles k {h} ↔ x ∈ swappedHoles k {h} := by
    constructor
    · intro hx
      have h' : x + u ∈ (swappedHoles k {h}).image (fun y => y + u) := by rw [hA]; exact hx
      rcases mem_image.mp h' with ⟨z, hz, hzu⟩
      have hzx : z = x := add_right_cancel hzu
      rwa [hzx] at hz
    · intro hx
      rw [← hA]
      exact mem_image.mpr ⟨x, hx, rfl⟩
  let x : ZMod (2 * k) := ((k + h : ℕ) : ZMod (2 * k))
  have hxiso : x ∈ swappedHoles k {h} ∧ x - 1 ∉ swappedHoles k {h} ∧
      x + 1 ∉ swappedHoles k {h} := (isolated_swappedHoles_singleton_iff hh hhK x).mpr rfl
  have hxuiso : x + u ∈ swappedHoles k {h} ∧ x + u - 1 ∉ swappedHoles k {h} ∧
      x + u + 1 ∉ swappedHoles k {h} := by
    refine ⟨(htrans x).mpr hxiso.1, ?_, ?_⟩
    · intro hx
      apply hxiso.2.1
      apply (htrans (x - 1)).mp
      convert hx using 1; abel
    · intro hx
      apply hxiso.2.2
      apply (htrans (x + 1)).mp
      convert hx using 1; abel
  have hfix := (isolated_swappedHoles_singleton_iff hh hhK (x + u)).mp hxuiso
  change x + u = x at hfix
  have hfix' : x + u = x + 0 := by simpa using hfix
  exact add_left_cancel hfix'

lemma boundary_swappedHoles_singleton_one_general {h : ℕ}
    (hh₀ : 1 ≤ h) (hh₁ : h ≤ k - 2) :
    boundary (swappedHoles k {h}) 1 = 3 := by
  by_cases hh : 2 * h < k
  · exact boundary_swappedHoles_singleton_one (by omega) hh
  · rw [boundary_reflected_singleHole hh₀ hh₁]
    exact boundary_swappedHoles_singleton_one (h := k - 1 - h) (by omega) (by omega)

lemma boundary_eq_three_of_affine_stabilizer_general {h : ℕ}
    (hh₀ : 1 ≤ h) (hh₁ : h ≤ k - 2) (v : (ZMod (2 * k))ˣ) (u : ZMod (2 * k))
    (hA : (swappedHoles k {h}).image (fun x => (v : ZMod (2 * k)) * x + u) =
      swappedHoles k {h}) :
    boundary (swappedHoles k {h}) (v : ZMod (2 * k)) = 3 ∧
      boundary (swappedHoles k {h}) ((v⁻¹ : (ZMod (2 * k))ˣ) : ZMod (2 * k)) = 3 := by
  rcases ZModInstantiation.boundary_unit_mul (swappedHoles k {h}) v u hA with ⟨h₁, h₂⟩
  rw [boundary_swappedHoles_singleton_one_general hh₀ hh₁] at h₁ h₂
  exact ⟨h₁, h₂.symm⟩

lemma circularDist_eq_one_or_three_of_boundary_eq_three_general {h : ℕ} {d : ZMod (2 * k)}
    (hk : 9 ≤ k) (hh : 2 ≤ h) (hhK : 2 * h < k) (hne : k ≠ 2 * h + 1)
    (hcut : boundary (swappedHoles k {h}) d = 3) :
    circularDist d = 1 ∨ circularDist d = 3 := by
  rw [boundary_swappedHoles_singleton (k := k) d (h := h) (by omega) hhK] at hcut
  have he := ZMod.natAbs_valMinAbs_le (n := 2 * k) d
  have hdiv : (2 * k) / 2 = k := by omega
  rw [hdiv] at he
  change circularDist d ≤ k at he
  split_ifs at hcut with h₀ h₁ h₂ h₃ <;> omega

lemma not_reflection_stabilizer_general {h : ℕ} (hh : 2 ≤ h) (hhK : h ≤ k - 3)
    (hne : k ≠ 2 * h + 1) (u : ZMod (2 * k))
    (hA : (swappedHoles k {h}).image (fun x => u - x) = swappedHoles k {h}) : False := by
  have href (x : ZMod (2 * k)) : u - x ∈ swappedHoles k {h} ↔ x ∈ swappedHoles k {h} := by
    constructor
    · intro hx
      have h' : u - x ∈ (swappedHoles k {h}).image (fun y => u - y) := by rw [hA]; exact hx
      rcases mem_image.mp h' with ⟨z, hz, hzu⟩
      have hzx : z = x := by linear_combination -hzu
      rwa [hzx] at hz
    · intro hx
      rw [← hA]
      exact mem_image.mpr ⟨x, hx, rfl⟩
  let x : ZMod (2 * k) := ((k + h : ℕ) : ZMod (2 * k))
  have hxiso : x ∈ swappedHoles k {h} ∧ x - 1 ∉ swappedHoles k {h} ∧
      x + 1 ∉ swappedHoles k {h} := (isolated_swappedHoles_singleton_iff hh hhK x).mpr rfl
  have hfiso : u - x ∈ swappedHoles k {h} ∧ u - x - 1 ∉ swappedHoles k {h} ∧
      u - x + 1 ∉ swappedHoles k {h} := by
    refine ⟨(href x).mpr hxiso.1, ?_, ?_⟩
    · intro hx
      apply hxiso.2.2
      apply (href (x + 1)).mp
      convert hx using 1; abel
    · intro hx
      apply hxiso.2.1
      apply (href (x - 1)).mp
      convert hx using 1; abel
  have hfix : u - x = x := (isolated_swappedHoles_singleton_iff hh hhK (u - x)).mp hfiso
  have hu' : u = x + x := by linear_combination hfix
  have hu : u = ((2 * h : ℕ) : ZMod (2 * k)) := by
    calc
      u = x + x := hu'
      _ = (((k + h) + (k + h) : ℕ) : ZMod (2 * k)) := by
        change ((k + h : ℕ) : ZMod (2 * k)) + ((k + h : ℕ) : ZMod (2 * k)) = _
        exact (Nat.cast_add (k + h) (k + h)).symm
      _ = ((2 * k + 2 * h : ℕ) : ZMod (2 * k)) := by
        rw [show k + h + (k + h) = 2 * k + 2 * h by omega]
      _ = ((2 * h : ℕ) : ZMod (2 * k)) := by
        rw [Nat.cast_add, ZMod.natCast_self]
        simp
  have hnegval : (-1 : ZMod (2 * k)).val = 2 * k - 1 := by
    have h := val_sub_natCast_of_lt (k := k) (x := 0) (d := 1)
      (by omega) (by omega) (by simp)
    simp only [Nat.cast_one] at h
    simpa using h
  by_cases hhalf : 2 * h < k
  · let y : ZMod (2 * k) := ((2 * h + 1 : ℕ) : ZMod (2 * k))
    have hyval : y.val = 2 * h + 1 := by
      dsimp [y]
      exact ZMod.val_natCast_of_lt (by omega)
    have hmem : y ∈ swappedHoles k {h} := by
      rw [mem_swappedHoles_singleton (k := k) (h := h) (x := y) (by omega), hyval]
      omega
    have hnot : u - y ∉ swappedHoles k {h} := by
      have heq : u - y = -1 := by
        rw [hu]
        dsimp [y]
        push_cast
        ring
      rw [heq, mem_swappedHoles_singleton (k := k) (h := h) (x := -1) (by omega), hnegval]
      omega
    exact hnot ((href y).mpr hmem)
  · have hmem : (0 : ZMod (2 * k)) ∈ swappedHoles k {h} := by
      rw [mem_swappedHoles_singleton (k := k) (h := h) (x := 0) (by omega)]
      simp
      omega
    have hnot : u - 0 ∉ swappedHoles k {h} := by
      rw [hu, sub_zero, mem_swappedHoles_singleton (k := k) (h := h)
        (x := ((2 * h : ℕ) : ZMod (2 * k))) (by omega),
        ZMod.val_natCast_of_lt (by omega : 2 * h < 2 * k)]
      omega
    exact hnot ((href 0).mpr hmem)
lemma not_boundary_eq_three_pair_general {h : ℕ} {v : (ZMod (2 * k))ˣ}
    (hk : 9 ≤ k) (hh : 2 ≤ h) (hhK : 2 * h < k) (hne : k ≠ 2 * h + 1) (hv1 : v ≠ 1) (hvneg : v ≠ -1)
    (h₁ : boundary (swappedHoles k {h}) (v : ZMod (2 * k)) = 3)
    (h₂ : boundary (swappedHoles k {h})
      ((v⁻¹ : (ZMod (2 * k))ˣ) : ZMod (2 * k)) = 3) : False := by
  have dist_ne_one (w : (ZMod (2 * k))ˣ) (hw1 : w ≠ 1) (hwneg : w ≠ -1) :
      circularDist (w : ZMod (2 * k)) ≠ 1 := by
    intro h
    rcases (circularDist_eq_natCast_iff (k := k) (e := 1) (by omega)
      (w : ZMod (2 * k))).mp h with h | h
    · apply hw1
      apply Units.ext
      simpa using h
    · apply hwneg
      apply Units.ext
      simpa using h
  have hvinv1 : v⁻¹ ≠ 1 := by
    intro h
    apply hv1
    have h' := congrArg (fun w : (ZMod (2 * k))ˣ => w⁻¹) h
    simpa using h'
  have hvinvneg : v⁻¹ ≠ -1 := by
    intro h
    apply hvneg
    have h' := congrArg (fun w : (ZMod (2 * k))ˣ => w⁻¹) h
    simpa using h'
  have hv3 : circularDist (v : ZMod (2 * k)) = 3 := by
    rcases circularDist_eq_one_or_three_of_boundary_eq_three_general hk hh hhK hne h₁ with h | h
    · exact (dist_ne_one v hv1 hvneg h).elim
    · exact h
  have hvi3 : circularDist ((v⁻¹ : (ZMod (2 * k))ˣ) : ZMod (2 * k)) = 3 := by
    rcases circularDist_eq_one_or_three_of_boundary_eq_three_general hk hh hhK hne h₂ with h | h
    · exact (dist_ne_one v⁻¹ hvinv1 hvinvneg h).elim
    · exact h
  have hv := (circularDist_eq_natCast_iff (k := k) (e := 3) (by omega)
    (v : ZMod (2 * k))).mp hv3
  have hvi := (circularDist_eq_natCast_iff (k := k) (e := 3) (by omega)
    ((v⁻¹ : (ZMod (2 * k))ˣ) : ZMod (2 * k))).mp hvi3
  have hmul : (v : ZMod (2 * k)) *
      ((v⁻¹ : (ZMod (2 * k))ˣ) : ZMod (2 * k)) = 1 := by
    simpa using congrArg (fun w : (ZMod (2 * k))ˣ => (w : ZMod (2 * k))) v.mul_inv
  rcases hv with hv | hv <;> rcases hvi with hvi | hvi <;> rw [hv, hvi] at hmul
  · norm_num at hmul
    have h8 : (8 : ZMod (2 * k)) = 0 := by linear_combination hmul
    have hd : (2 * k : ℤ) ∣ (8 : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (8 : ℤ) (2 * k)).mp
      simpa using h8
    have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 8) hd
    omega
  · norm_num at hmul
    have h10 : (10 : ZMod (2 * k)) = 0 := by linear_combination -hmul
    have hd : (2 * k : ℤ) ∣ (10 : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (10 : ℤ) (2 * k)).mp
      simpa using h10
    have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 10) hd
    omega
  · norm_num at hmul
    have h10 : (10 : ZMod (2 * k)) = 0 := by linear_combination -hmul
    have hd : (2 * k : ℤ) ∣ (10 : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (10 : ℤ) (2 * k)).mp
      simpa using h10
    have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 10) hd
    omega
  · norm_num at hmul
    have h8 : (8 : ZMod (2 * k)) = 0 := by linear_combination hmul
    have hd : (2 * k : ℤ) ∣ (8 : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (8 : ℤ) (2 * k)).mp
      simpa using h8
    have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 8) hd
    omega


lemma affine_stabilizer_general_eq_id {h : ℕ} (hk : 9 ≤ k)
    (hh : 2 ≤ h) (hhK : h ≤ k - 3) (hne : k ≠ 2 * h + 1)
    (v : (ZMod (2 * k))ˣ) (u : ZMod (2 * k))
    (hA : (swappedHoles k {h}).image (fun x => (v : ZMod (2 * k)) * x + u) =
      swappedHoles k {h}) : v = 1 ∧ u = 0 := by
  have hh₀ : 1 ≤ h := by omega
  have hh₁ : h ≤ k - 2 := by omega
  have hmult : v = 1 ∨ v = -1 := by
    by_cases hv1 : v = 1
    · exact Or.inl hv1
    by_cases hvneg : v = -1
    · exact Or.inr hvneg
    exfalso
    by_cases hhalf : 2 * h < k
    · have hb := boundary_eq_three_of_affine_stabilizer_general hh₀ hh₁ v u hA
      exact not_boundary_eq_three_pair_general hk hh hhalf hne hv1 hvneg hb.1 hb.2
    · have hb := boundary_eq_three_of_affine_stabilizer_general hh₀ hh₁ v u hA
      have hr₁ := boundary_reflected_singleHole (k := k) hh₀ hh₁ (v : ZMod (2 * k))
      have hr₂ := boundary_reflected_singleHole (k := k) hh₀ hh₁
        ((v⁻¹ : (ZMod (2 * k))ˣ) : ZMod (2 * k))
      have hb₁ : boundary (swappedHoles k {k - 1 - h}) (v : ZMod (2 * k)) = 3 := by
        rw [← hr₁]
        exact hb.1
      have hb₂ : boundary (swappedHoles k {k - 1 - h})
          ((v⁻¹ : (ZMod (2 * k))ˣ) : ZMod (2 * k)) = 3 := by
        rw [← hr₂]
        exact hb.2
      exact not_boundary_eq_three_pair_general (h := k - 1 - h) hk (by omega) (by omega)
        (by omega) hv1 hvneg hb₁ hb₂
  rcases hmult with hv | hv
  · subst v
    refine ⟨rfl, eq_zero_of_translation_stabilizer_general hh hhK u ?_⟩
    simpa using hA
  · subst v
    have hA' : (swappedHoles k {h}).image (fun x => u - x) = swappedHoles k {h} := by
      simpa [sub_eq_add_neg, add_comm] using hA
    exact (not_reflection_stabilizer_general hh hhK hne u hA').elim

lemma mem_reflection_hole_one (hk : 3 ≤ k) (x : ZMod (2 * k)) :
    ((k + 1 : ℕ) : ZMod (2 * k)) - x ∈ swappedHoles k {1} ↔
      x ∈ swappedHoles k {1} := by
  have hP₁ := mem_swappedHoles_singleton (k := k) (h := 1)
    (x := ((k + 1 : ℕ) : ZMod (2 * k)) - x) (by omega)
  have hP₂ := mem_swappedHoles_singleton (k := k) (h := 1) (x := x) (by omega)
  rw [hP₁, hP₂]
  by_cases hx : x.val ≤ k + 1
  · have hval := val_natCast_sub_of_le (k := k) (c := k + 1) (x := x) (by omega) hx
    rw [hval]
    have hx2 := ZMod.val_lt x
    omega
  · have hval := val_natCast_sub_of_lt (k := k) (c := k + 1) (x := x) (by omega) (by omega)
    rw [hval]
    have hx2 := ZMod.val_lt x
    omega

lemma mem_reflection_hole_last (hk : 3 ≤ k) (x : ZMod (2 * k)) :
    ((k - 3 : ℕ) : ZMod (2 * k)) - x ∈ swappedHoles k {k - 2} ↔
      x ∈ swappedHoles k {k - 2} := by
  have hP₁ := mem_swappedHoles_singleton (k := k) (h := k - 2)
    (x := ((k - 3 : ℕ) : ZMod (2 * k)) - x) (by omega)
  have hP₂ := mem_swappedHoles_singleton (k := k) (h := k - 2) (x := x) (by omega)
  rw [hP₁, hP₂]
  by_cases hx : x.val ≤ k - 3
  · have hval := val_natCast_sub_of_le (k := k) (c := k - 3) (x := x) (by omega) hx
    rw [hval]
    have hx2 := ZMod.val_lt x
    omega
  · have hval := val_natCast_sub_of_lt (k := k) (c := k - 3) (x := x) (by omega) (by omega)
    rw [hval]
    have hx2 := ZMod.val_lt x
    omega

lemma mem_reflection_hole_middle {h : ℕ} (hh₀ : 1 ≤ h) (hh₁ : h ≤ k - 2)
    (hmid : k = 2 * h + 1) (x : ZMod (2 * k)) :
    ((k - 1 : ℕ) : ZMod (2 * k)) - x ∈ swappedHoles k {h} ↔
      x ∈ swappedHoles k {h} := by
  have h' := mem_reflected_singleHole (k := k) hh₀ hh₁ x
  have hh : k - 1 - h = h := by omega
  rwa [hh] at h'

lemma not_isSumsetProperty_of_reflection_stabilizer {h : ℕ} (hk : 2 ≤ k)
    (u : ZMod (2 * k))
    (hA : (swappedHoles k {h}).image (fun x => u - x) = swappedHoles k {h}) :
    ¬ IsSumsetProperty (swappedHoles k {h}) := by
  intro hSP
  have hstab : (swappedHoles k {h}).image
      (fun a => u - ZModInstantiation.mulUnitAddEquiv (1 : (ZMod (2 * k))ˣ) a) =
      swappedHoles k {h} := by
    simpa [ZModInstantiation.mulUnitAddEquiv] using hA
  have hmiss := (missing_iff_affine_stabilizer (swappedHoles k {h}) (univ \ swappedHoles k {h})
    rfl (ZModInstantiation.mulUnitAddEquiv (1 : (ZMod (2 * k))ˣ)) u).mpr hstab
  have h := (hSP 1 u).mp hmiss
  exact unit_one_ne_neg_one hk h.1

lemma not_isSumsetProperty_of_bad_large {h : ℕ} (hk : 9 ≤ k)
    (hh₀ : 1 ≤ h) (hh₁ : h ≤ k - 2)
    (hbad : ¬ (h ≠ 1 ∧ h ≠ k - 2 ∧ k ≠ 2 * h + 1)) :
    ¬ IsSumsetProperty (swappedHoles k {h}) := by
  by_cases hh1 : h = 1
  · subst h
    apply not_isSumsetProperty_of_reflection_stabilizer (by omega) ((k + 1 : ℕ) : ZMod (2 * k))
    apply image_reflection_eq_of_mem_iff
    exact mem_reflection_hole_one (by omega)
  by_cases hhlast : h = k - 2
  · subst h
    apply not_isSumsetProperty_of_reflection_stabilizer (by omega) ((k - 3 : ℕ) : ZMod (2 * k))
    apply image_reflection_eq_of_mem_iff
    exact mem_reflection_hole_last (by omega)
  · apply not_isSumsetProperty_of_reflection_stabilizer (by omega) ((k - 1 : ℕ) : ZMod (2 * k))
    apply image_reflection_eq_of_mem_iff
    exact mem_reflection_hole_middle hh₀ hh₁ (by omega)

/-- The exact good cases in the sharp single-hole classification. -/
def SingleHoleGood (k h : ℕ) : Prop :=
  h ≠ 1 ∧ h ≠ k - 2 ∧ k ≠ 2 * h + 1 ∧
    ¬ ((k = 6 ∧ h = 2) ∨ (k = 6 ∧ h = 3) ∨ (k = 7 ∧ h = 2) ∨ (k = 7 ∧ h = 4))

lemma isSumsetProperty_singleHole_of_nine_le {h : ℕ} (hk : 9 ≤ k)
    (hh₀ : 1 ≤ h) (hh₁ : h ≤ k - 2) :
    IsSumsetProperty (swappedHoles k {h}) ↔ SingleHoleGood k h := by
  have hgood : SingleHoleGood k h ↔ (h ≠ 1 ∧ h ≠ k - 2 ∧ k ≠ 2 * h + 1) := by
    unfold SingleHoleGood
    omega
  rw [hgood]
  constructor
  · intro hSP
    by_contra hbad
    exact not_isSumsetProperty_of_bad_large hk hh₀ hh₁ hbad hSP
  · rintro ⟨hh1, hhlast, hne⟩
    apply isSumsetProperty_of_affine_rigid
    intro v u hA
    exact affine_stabilizer_general_eq_id hk (by omega) (by omega) hne v u hA

lemma isSumsetProperty_singleHole_small_three {h : ℕ}
    (hh₀ : 1 ≤ h) (hh₁ : h ≤ 3 - 2) :
    IsSumsetProperty (swappedHoles 3 {h}) ↔ SingleHoleGood 3 h := by
  interval_cases h <;> (unfold IsSumsetProperty SingleHoleGood; decide)

lemma isSumsetProperty_singleHole_small_four {h : ℕ}
    (hh₀ : 1 ≤ h) (hh₁ : h ≤ 4 - 2) :
    IsSumsetProperty (swappedHoles 4 {h}) ↔ SingleHoleGood 4 h := by
  interval_cases h <;> (unfold IsSumsetProperty SingleHoleGood; decide)

lemma isSumsetProperty_singleHole_small_five {h : ℕ}
    (hh₀ : 1 ≤ h) (hh₁ : h ≤ 5 - 2) :
    IsSumsetProperty (swappedHoles 5 {h}) ↔ SingleHoleGood 5 h := by
  interval_cases h <;> (unfold IsSumsetProperty SingleHoleGood; decide)

lemma isSumsetProperty_singleHole_small_six {h : ℕ}
    (hh₀ : 1 ≤ h) (hh₁ : h ≤ 6 - 2) :
    IsSumsetProperty (swappedHoles 6 {h}) ↔ SingleHoleGood 6 h := by
  interval_cases h <;> (unfold IsSumsetProperty SingleHoleGood; decide)

lemma isSumsetProperty_singleHole_small_seven {h : ℕ}
    (hh₀ : 1 ≤ h) (hh₁ : h ≤ 7 - 2) :
    IsSumsetProperty (swappedHoles 7 {h}) ↔ SingleHoleGood 7 h := by
  interval_cases h <;> (unfold IsSumsetProperty SingleHoleGood; decide)

lemma isSumsetProperty_singleHole_small_eight {h : ℕ}
    (hh₀ : 1 ≤ h) (hh₁ : h ≤ 8 - 2) :
    IsSumsetProperty (swappedHoles 8 {h}) ↔ SingleHoleGood 8 h := by
  interval_cases h <;> (unfold IsSumsetProperty SingleHoleGood; decide)

/-! **Complete single-hole classification.**  For `k ≥ 3` and
`1 ≤ h ≤ k-2`, `A_{h}` has the sumset property iff `SingleHoleGood k h`
holds.  The cases `k ≥ 9` follow from the affine-rigidity lemmas; the
finite cases `k = 3,...,8` are checked by `decide`. -/

/-- Complete sharp classification of every single swapped hole. -/
lemma isSumsetProperty_singleHole_iff {k h : ℕ} [NeZero (2 * k)]
    (hk : 3 ≤ k) (hh₀ : 1 ≤ h) (hh₁ : h ≤ k - 2) :
    IsSumsetProperty (swappedHoles k {h}) ↔ SingleHoleGood k h := by
  by_cases hk9 : 9 ≤ k
  · exact isSumsetProperty_singleHole_of_nine_le hk9 hh₀ hh₁
  · have hk8 : k ≤ 8 := by omega
    interval_cases k
    · exact isSumsetProperty_singleHole_small_three hh₀ hh₁
    · exact isSumsetProperty_singleHole_small_four hh₀ hh₁
    · exact isSumsetProperty_singleHole_small_five hh₀ hh₁
    · exact isSumsetProperty_singleHole_small_six hh₀ hh₁
    · exact isSumsetProperty_singleHole_small_seven hh₀ hh₁
    · exact isSumsetProperty_singleHole_small_eight hh₀ hh₁

/-! Auxiliary refinement for the finite-support theorem: if the exact
boundary equality `∂_{A_H}(1) = 2c+1` is available and
`k ≥ M + 2|H| + 2c + 2`, a unit multiplier with circular distance at least
`k - M` cannot occur in a stabilizer. -/

end GeneralSingleHole

end PuncturedIntervalSumsets


/-!
# Chapter 19. The (m-1,m,m+1) obstruction family

*Source module: `PuncturedIntervalObstruction.lean`.*

For every `m ≥ 2`, the set

  A_m = {0,...,m-1} ∪ {2m-1,...,3m-1} ∪ {4m,...,5m-2} ⊆ Z/6mZ

has a nontrivial affine stabilizer.  Writing `x = qm + r` with
`q in Z/6Z` and `0 ≤ r < m`, the set is described by the column rule
`q in {0,2,4}` for `r < m-1` and `q in {0,1,2}` for `r = m-1`.  The
explicit affine maps `q' = q - 2r - 2`, `q' = -q - 2r + 2`, and
`q' = -q + 2r` (modulo 6) preserve the rule according to `m mod 3`.
Consequently the sumset property fails for every `m ≥ 2`.
-/


set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

open Finset

namespace PuncturedIntervalSumsets

/-- The `(m-1,m,m+1)` obstruction set in `ZMod (6*m)`, using a computable
enumeration of the residue classes. -/
def obstructionSet (m : ℕ) : Finset (ZMod (6 * m)) :=
  ((range (6 * m)).image fun i : ℕ => (i : ZMod (6 * m))).filter fun x =>
    x.val < m ∨ (2 * m - 1 ≤ x.val ∧ x.val ≤ 3 * m - 1) ∨
      (4 * m ≤ x.val ∧ x.val ≤ 5 * m - 2)

/-- Membership by quotient and remainder columns.  The last column `r+1=m`
has indices `{0,1,2}`; every earlier column has indices `{0,2,4}`. -/
def obstructionColumn (m q r : ℕ) : Prop :=
  (r + 1 < m ∧ (q = 0 ∨ q = 2 ∨ q = 4)) ∨
    (r + 1 = m ∧ (q = 0 ∨ q = 1 ∨ q = 2))

variable {m : ℕ} [NeZero (6 * m)]

lemma mem_obstructionSet {x : ZMod (6 * m)} :
    x ∈ obstructionSet m ↔
      x.val < m ∨ (2 * m - 1 ≤ x.val ∧ x.val ≤ 3 * m - 1) ∨
        (4 * m ≤ x.val ∧ x.val ≤ 5 * m - 2) := by
  classical
  simp only [obstructionSet, mem_filter, mem_image, mem_range]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hx⟩
    simpa only [ZMod.val_natCast_of_lt hi] using hx
  · intro hx
    exact ⟨⟨x.val, ZMod.val_lt x, ZMod.natCast_zmod_val x⟩, hx⟩

lemma mem_obstructionSet_iff_column (hm : 2 ≤ m) (x : ZMod (6 * m)) :
    x ∈ obstructionSet m ↔ obstructionColumn m (x.val / m) (x.val % m) := by
  have hmpos : 0 < m := by omega
  let q := x.val / m
  let r := x.val % m
  have hq : q < 6 := by
    dsimp [q]
    exact (Nat.div_lt_iff_lt_mul hmpos).mpr (ZMod.val_lt x)
  have hr : r < m := by
    dsimp [r]
    exact Nat.mod_lt _ hmpos
  have hdecomp : m * q + r = x.val := by
    dsimp [q, r]
    exact Nat.div_add_mod _ _
  rw [mem_obstructionSet]
  change _ ↔ obstructionColumn m q r
  unfold obstructionColumn
  interval_cases q <;> omega

lemma obstructionColumn_case_zero {m q r : ℕ} (hm : m % 3 = 0)
    (h : obstructionColumn m q r) :
    obstructionColumn m ((q + 4 * q * m + 4 * r + 4) % 6) r := by
  have hm' := Nat.mod_add_div m 3
  rw [hm] at hm'
  unfold obstructionColumn at h ⊢
  rcases h with ⟨hr, hq⟩ | ⟨hr, hq⟩
  · refine Or.inl ⟨hr, ?_⟩
    rcases hq with rfl | rfl | rfl <;> omega
  · refine Or.inr ⟨hr, ?_⟩
    rcases hq with rfl | rfl | rfl <;> omega

lemma obstructionColumn_case_one {m q r : ℕ} (hm : m % 3 = 1)
    (h : obstructionColumn m q r) :
    obstructionColumn m ((q + 4 * q * m + 4 * r + 2) % 6) r := by
  have hm' := Nat.mod_add_div m 3
  rw [hm] at hm'
  unfold obstructionColumn at h ⊢
  rcases h with ⟨hr, hq⟩ | ⟨hr, hq⟩
  · refine Or.inl ⟨hr, ?_⟩
    rcases hq with rfl | rfl | rfl <;> omega
  · refine Or.inr ⟨hr, ?_⟩
    rcases hq with rfl | rfl | rfl <;> omega

lemma obstructionColumn_case_two {m q r : ℕ} (hm : m % 3 = 2)
    (h : obstructionColumn m q r) :
    obstructionColumn m ((q + 2 * q * m + 2 * r) % 6) r := by
  have hm' := Nat.mod_add_div m 3
  rw [hm] at hm'
  unfold obstructionColumn at h ⊢
  rcases h with ⟨hr, hq⟩ | ⟨hr, hq⟩
  · refine Or.inl ⟨hr, ?_⟩
    rcases hq with rfl | rfl | rfl <;> omega
  · refine Or.inr ⟨hr, ?_⟩
    rcases hq with rfl | rfl | rfl <;> omega

lemma eq_natCast_div_mod (x : ZMod (6 * m)) :
    x = ((m * (x.val / m) + x.val % m : ℕ) : ZMod (6 * m)) := by
  rw [Nat.div_add_mod, ZMod.natCast_zmod_val]

lemma val_natCast_columns (hm : 2 ≤ m) {q r : ℕ} (hq : q < 6) (hr : r < m) :
    ((m * q + r : ℕ) : ZMod (6 * m)).val = m * q + r := by
  apply ZMod.val_natCast_of_lt
  have hmul := Nat.mul_lt_mul_of_pos_right hq (show 0 < m by omega)
  nlinarith

lemma div_mod_columns (hm : 0 < m) {q r : ℕ} (hr : r < m) :
    (m * q + r) / m = q ∧ (m * q + r) % m = r := by
  apply (Nat.div_mod_unique (a := m * q + r) (b := m) (d := q) (c := r) hm).mpr
  exact ⟨by ac_rfl, hr⟩

lemma affine_canonical_eq (c u q q₂ r : ℕ)
    (h : q + c * q * m + c * r + u ≡ q₂ [MOD 6]) :
    (((1 + c * m : ℕ) : ZMod (6 * m)) * ((m * q + r : ℕ) : ZMod (6 * m)) +
      ((u * m : ℕ) : ZMod (6 * m))) = ((m * q₂ + r : ℕ) : ZMod (6 * m)) := by
  rw [← Nat.cast_mul, ← Nat.cast_add]
  apply (ZMod.natCast_eq_natCast_iff _ _ (6 * m)).mpr
  convert (h.mul_right' m).add_left r using 1 <;> ring

lemma mem_obstructionSet_canonical (hm : 2 ≤ m) {q r : ℕ}
    (hq : q < 6) (hr : r < m) :
    ((m * q + r : ℕ) : ZMod (6 * m)) ∈ obstructionSet m ↔
      obstructionColumn m q r := by
  rw [mem_obstructionSet_iff_column hm, val_natCast_columns hm hq hr]
  have h := div_mod_columns (m := m) (q := q) (r := r) (by omega) hr
  rw [h.1, h.2]

/-! The three column transformations `q' = q - 2r - 2`,
`q' = -q - 2r + 2`, and `q' = -q + 2r` modulo `6` preserve the column rules
`{0,2,4}` and `{0,1,2}`.  The following lemmas turn these computations into
image equalities for `obstructionSet m`. -/

lemma mem_obstructionSet_affine_canonical (hm : 2 ≤ m) {c u q r : ℕ}
    (hr : r < m)
    (hcol₂ : obstructionColumn m ((q + c * q * m + c * r + u) % 6) r) :
    (((1 + c * m : ℕ) : ZMod (6 * m)) * ((m * q + r : ℕ) : ZMod (6 * m)) +
      ((u * m : ℕ) : ZMod (6 * m))) ∈ obstructionSet m := by
  let q₂ := (q + c * q * m + c * r + u) % 6
  have hq₂ : q₂ < 6 := by
    dsimp [q₂]
    exact Nat.mod_lt _ (by omega)
  have hmod : q + c * q * m + c * r + u ≡ q₂ [MOD 6] := by
    dsimp [q₂]
    exact (Nat.mod_modEq _ _).symm
  rw [affine_canonical_eq c u q q₂ r hmod]
  exact (mem_obstructionSet_canonical hm hq₂ hr).mpr hcol₂

lemma obstructionSet_mapsTo_case_zero (hm : 2 ≤ m) (hm3 : m % 3 = 0) :
    ∀ x ∈ obstructionSet m,
      (((1 + 4 * m : ℕ) : ZMod (6 * m)) * x + ((4 * m : ℕ) : ZMod (6 * m))) ∈
        obstructionSet m := by
  intro x hx
  have hcol := (mem_obstructionSet_iff_column hm x).mp hx
  rw [eq_natCast_div_mod x]
  refine mem_obstructionSet_affine_canonical hm (c := 4) (u := 4)
    (q := x.val / m) (r := x.val % m) ?_ ?_
  · exact Nat.mod_lt _ (by omega)
  · exact obstructionColumn_case_zero hm3 hcol

lemma obstructionSet_mapsTo_case_one (hm : 2 ≤ m) (hm3 : m % 3 = 1) :
    ∀ x ∈ obstructionSet m,
      (((1 + 4 * m : ℕ) : ZMod (6 * m)) * x + ((2 * m : ℕ) : ZMod (6 * m))) ∈
        obstructionSet m := by
  intro x hx
  have hcol := (mem_obstructionSet_iff_column hm x).mp hx
  rw [eq_natCast_div_mod x]
  refine mem_obstructionSet_affine_canonical hm (c := 4) (u := 2)
    (q := x.val / m) (r := x.val % m) ?_ ?_
  · exact Nat.mod_lt _ (by omega)
  · exact obstructionColumn_case_one hm3 hcol

lemma obstructionSet_mapsTo_case_two (hm : 2 ≤ m) (hm3 : m % 3 = 2) :
    ∀ x ∈ obstructionSet m,
      (((1 + 2 * m : ℕ) : ZMod (6 * m)) * x + ((0 * m : ℕ) : ZMod (6 * m))) ∈
        obstructionSet m := by
  intro x hx
  have hcol := (mem_obstructionSet_iff_column hm x).mp hx
  rw [eq_natCast_div_mod x]
  refine mem_obstructionSet_affine_canonical hm (c := 2) (u := 0)
    (q := x.val / m) (r := x.val % m) ?_ ?_
  · exact Nat.mod_lt _ (by omega)
  · exact obstructionColumn_case_two hm3 hcol

lemma isUnit_one_add_four_mul (hm3 : m % 3 = 0 ∨ m % 3 = 1) :
    IsUnit (((1 + 4 * m : ℕ) : ZMod (6 * m))) := by
  have h2 : (1 + 4 * m).Coprime 2 := by
    rw [Nat.coprime_two_right, Nat.odd_iff]
    omega
  have h3 : (1 + 4 * m).Coprime 3 := by
    rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd,
      Nat.dvd_iff_mod_eq_zero]
    rcases hm3 with hm3 | hm3 <;> omega
  have h6 : (1 + 4 * m).Coprime 6 := by
    simpa using h2.mul_right h3
  have hmm : (1 + 4 * m).Coprime m := by
    have h := (Nat.coprime_add_mul_left_left 1 m 4).mpr (Nat.coprime_one_left m)
    simpa [Nat.mul_comm] using h
  exact (ZMod.isUnit_iff_coprime (1 + 4 * m) (6 * m)).mpr (h6.mul_right hmm)

lemma isUnit_one_add_two_mul (hm3 : m % 3 = 2) :
    IsUnit (((1 + 2 * m : ℕ) : ZMod (6 * m))) := by
  have h2 : (1 + 2 * m).Coprime 2 := by
    rw [Nat.coprime_two_right, Nat.odd_iff]
    omega
  have h3 : (1 + 2 * m).Coprime 3 := by
    rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd,
      Nat.dvd_iff_mod_eq_zero]
    omega
  have h6 : (1 + 2 * m).Coprime 6 := by
    simpa using h2.mul_right h3
  have hmm : (1 + 2 * m).Coprime m := by
    have h := (Nat.coprime_add_mul_left_left 1 m 2).mpr (Nat.coprime_one_left m)
    simpa [Nat.mul_comm] using h
  exact (ZMod.isUnit_iff_coprime (1 + 2 * m) (6 * m)).mpr (h6.mul_right hmm)

lemma affine_injective_of_isUnit {G : Type*} [Ring G] {w u : G}
    (hw : IsUnit w) : Function.Injective (fun x => w * x + u) := by
  intro x y hxy
  apply hw.mul_right_injective
  exact add_right_cancel hxy

lemma image_eq_self_of_mapsTo_of_injective {G : Type*} [DecidableEq G]
    (A : Finset G) (f : G → G) (hf : Function.Injective f)
    (h : ∀ x ∈ A, f x ∈ A) : A.image f = A := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases mem_image.mp hx with ⟨a, ha, rfl⟩
    exact h a ha
  · exact le_of_eq (card_image_of_injective A hf).symm

lemma obstructionSet_image_case_zero (hm : 2 ≤ m) (hm3 : m % 3 = 0) :
    (obstructionSet m).image (fun x =>
      ((1 + 4 * m : ℕ) : ZMod (6 * m)) * x + ((4 * m : ℕ) : ZMod (6 * m))) =
        obstructionSet m := by
  classical
  refine image_eq_self_of_mapsTo_of_injective (obstructionSet m)
    (fun x => ((1 + 4 * m : ℕ) : ZMod (6 * m)) * x +
      ((4 * m : ℕ) : ZMod (6 * m))) ?_ ?_
  · exact affine_injective_of_isUnit (isUnit_one_add_four_mul (Or.inl hm3))
  · exact obstructionSet_mapsTo_case_zero hm hm3

lemma obstructionSet_image_case_one (hm : 2 ≤ m) (hm3 : m % 3 = 1) :
    (obstructionSet m).image (fun x =>
      ((1 + 4 * m : ℕ) : ZMod (6 * m)) * x + ((2 * m : ℕ) : ZMod (6 * m))) =
        obstructionSet m := by
  classical
  refine image_eq_self_of_mapsTo_of_injective (obstructionSet m)
    (fun x => ((1 + 4 * m : ℕ) : ZMod (6 * m)) * x +
      ((2 * m : ℕ) : ZMod (6 * m))) ?_ ?_
  · exact affine_injective_of_isUnit (isUnit_one_add_four_mul (Or.inr hm3))
  · exact obstructionSet_mapsTo_case_one hm hm3

lemma obstructionSet_image_case_two (hm : 2 ≤ m) (hm3 : m % 3 = 2) :
    (obstructionSet m).image (fun x =>
      ((1 + 2 * m : ℕ) : ZMod (6 * m)) * x + ((0 * m : ℕ) : ZMod (6 * m))) =
        obstructionSet m := by
  classical
  refine image_eq_self_of_mapsTo_of_injective (obstructionSet m)
    (fun x => ((1 + 2 * m : ℕ) : ZMod (6 * m)) * x +
      ((0 * m : ℕ) : ZMod (6 * m))) ?_ ?_
  · exact affine_injective_of_isUnit (isUnit_one_add_two_mul hm3)
  · exact obstructionSet_mapsTo_case_two hm hm3

lemma one_add_four_mul_ne_one (hm : 2 ≤ m) :
    (((1 + 4 * m : ℕ) : ZMod (6 * m))) ≠ 1 := by
  letI : Fact (1 < 6 * m) := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega : 1 + 4 * m < 6 * m), ZMod.val_one] at hv
  omega

lemma one_add_two_mul_ne_one (hm : 2 ≤ m) :
    (((1 + 2 * m : ℕ) : ZMod (6 * m))) ≠ 1 := by
  letI : Fact (1 < 6 * m) := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega : 1 + 2 * m < 6 * m), ZMod.val_one] at hv
  omega

lemma one_add_four_mul_eq_one_sub_two_mul :
    (((1 + 4 * m : ℕ) : ZMod (6 * m))) =
      1 - ((2 * m : ℕ) : ZMod (6 * m)) := by
  have h := ZMod.natCast_self (6 * m)
  push_cast at h ⊢
  linear_combination h

lemma four_mul_eq_neg_two_mul :
    (((4 * m : ℕ) : ZMod (6 * m))) = -((2 * m : ℕ) : ZMod (6 * m)) := by
  have h := ZMod.natCast_self (6 * m)
  push_cast at h ⊢
  linear_combination h

lemma obstructionSet_image_article_case_zero (hm : 2 ≤ m) (hm3 : m % 3 = 0) :
    (obstructionSet m).image (fun x =>
      (1 - ((2 * m : ℕ) : ZMod (6 * m))) * x -
        ((2 * m : ℕ) : ZMod (6 * m))) = obstructionSet m := by
  have h := obstructionSet_image_case_zero hm hm3
  rw [one_add_four_mul_eq_one_sub_two_mul, four_mul_eq_neg_two_mul] at h
  simpa only [sub_eq_add_neg] using h

lemma obstructionSet_image_article_case_one (hm : 2 ≤ m) (hm3 : m % 3 = 1) :
    (obstructionSet m).image (fun x =>
      (1 - ((2 * m : ℕ) : ZMod (6 * m))) * x +
        ((2 * m : ℕ) : ZMod (6 * m))) = obstructionSet m := by
  have h := obstructionSet_image_case_one hm hm3
  rwa [one_add_four_mul_eq_one_sub_two_mul] at h

lemma obstructionSet_image_article_case_two (hm : 2 ≤ m) (hm3 : m % 3 = 2) :
    (obstructionSet m).image (fun x =>
      (((1 + 2 * m : ℕ) : ZMod (6 * m))) * x + 0) = obstructionSet m := by
  simpa using obstructionSet_image_case_two hm hm3

/-! **The obstruction family has nontrivial stabilizers.**  In each residue
class of `m mod 3`, the displayed multiplier is a unit distinct from `1`
and the corresponding affine map preserves `obstructionSet m`. -/

/-- For every `m ≥ 2`, the obstruction set has a unit affine stabilizer with
multiplier different from one.  The three witnesses are exactly the article's
cases `m mod 3 = 0, 1, 2`. -/
theorem obstructionSet_exists_nontrivial_affine_stabilizer (hm : 2 ≤ m) :
    ∃ w u : ZMod (6 * m), IsUnit w ∧ w ≠ 1 ∧
      (obstructionSet m).image (fun x => w * x + u) = obstructionSet m := by
  have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm3 with hm3 | hm3 | hm3
  · refine ⟨1 - ((2 * m : ℕ) : ZMod (6 * m)),
      -((2 * m : ℕ) : ZMod (6 * m)), ?_, ?_, ?_⟩
    · rw [← one_add_four_mul_eq_one_sub_two_mul]
      exact isUnit_one_add_four_mul (Or.inl hm3)
    · rw [← one_add_four_mul_eq_one_sub_two_mul]
      exact one_add_four_mul_ne_one hm
    · simpa only [sub_eq_add_neg] using obstructionSet_image_article_case_zero hm hm3
  · refine ⟨1 - ((2 * m : ℕ) : ZMod (6 * m)),
      ((2 * m : ℕ) : ZMod (6 * m)), ?_, ?_, ?_⟩
    · rw [← one_add_four_mul_eq_one_sub_two_mul]
      exact isUnit_one_add_four_mul (Or.inr hm3)
    · rw [← one_add_four_mul_eq_one_sub_two_mul]
      exact one_add_four_mul_ne_one hm
    · exact obstructionSet_image_article_case_one hm hm3
  · refine ⟨((1 + 2 * m : ℕ) : ZMod (6 * m)), 0, ?_, ?_, ?_⟩
    · exact isUnit_one_add_two_mul hm3
    · exact one_add_two_mul_ne_one hm
    · exact obstructionSet_image_article_case_two hm hm3

/-! `IsSumsetPropertyMod` is the missing-residue form of the sumset property
for an arbitrary modulus `n`; at `n = 2k` it is definitionally equal to
`IsSumsetProperty`. -/

/-- The sumset property at an arbitrary modulus.  At `n = 2*k` this is
definitionally the existing `IsSumsetProperty`. -/
def IsSumsetPropertyMod {n : ℕ} [NeZero n] (A : Finset (ZMod n)) : Prop :=
  ∀ (v : (ZMod n)ˣ) (u : ZMod n),
    u ∉ sumset A ((univ \ A).image (ZModInstantiation.mulUnitAddEquiv v)) ↔
      (v = -1 ∧ u = 0)

lemma isSumsetPropertyMod_two_mul {k : ℕ} [NeZero (2 * k)]
    (A : Finset (ZMod (2 * k))) :
    IsSumsetPropertyMod (n := 2 * k) A ↔ IsSumsetProperty A := Iff.rfl

lemma not_isSumsetPropertyMod_of_isUnit_stabilizer_ne_one
    {n : ℕ} [NeZero n] {A : Finset (ZMod n)} {w u : ZMod n}
    (hw : IsUnit w) (hw1 : w ≠ 1)
    (hA : A.image (fun x => w * x + u) = A) : ¬ IsSumsetPropertyMod A := by
  intro hSP
  let v : (ZMod n)ˣ := -hw.unit
  have hv : (v : ZMod n) = -w := by
    simp [v]
  have hfix : A.image (fun a => u - (v : ZMod n) * a) = A := by
    have hfun : (fun a => u - (v : ZMod n) * a) = (fun a => w * a + u) := by
      funext a
      rw [hv]
      ring
    rw [hfun]
    exact hA
  have hmiss : u ∉ sumset A ((univ \ A).image
      (ZModInstantiation.mulUnitAddEquiv v)) := by
    apply (missing_iff_affine_stabilizer A (univ \ A) rfl
      (ZModInstantiation.mulUnitAddEquiv v) u).mpr
    simpa [ZModInstantiation.mulUnitAddEquiv] using hfix
  have hbad := (hSP v u).mp hmiss
  apply hw1
  have hval := congrArg (fun z : (ZMod n)ˣ => (z : ZMod n)) hbad.1
  rw [hv] at hval
  simp only [Units.val_neg, Units.val_one] at hval
  linear_combination -hval

/-- Every member of the `(m-1,m,m+1)` family fails the sumset property. -/
theorem not_isSumsetPropertyMod_obstructionSet (hm : 2 ≤ m) :
    ¬ IsSumsetPropertyMod (obstructionSet m) := by
  obtain ⟨w, u, hw, hw1, hA⟩ := obstructionSet_exists_nontrivial_affine_stabilizer hm
  exact not_isSumsetPropertyMod_of_isUnit_stabilizer_ne_one hw hw1 hA

end PuncturedIntervalSumsets


/-!
# Part IV. Auxiliary questions and endpoint estimates (article Section 5)
-/

/-!
# Chapter 20. The sharp Ruzsa-distance bound 7k/4

*Source module: `RuzsaBound.lean`.*

If `A` and `B` are half-sized subsets of `Z/2kZ` and `A + A` is the whole
group, then `|A+B| ≥ 7k/4` and `|A−B| ≥ 7k/4`, and equality is attained for
every `k` divisible by `4`.  The proof identifies the period subgroup
`Per(A)`: when a point is missing from `A+B`, `B` is a translate of
`comp A` and the missing part is `G \ Per(A)`.  The quotient `G/Per(A)`
cannot have order `2`, `4`, or `6`, so it has order at least `8` and
`|Per(A)| ≤ k/4`.  Sharpness is obtained by pulling back the extremal set
`C = {0,1,2,5}` of `Z/8Z`.
-/


set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

open Finset

namespace PuncturedIntervalSumsets

section Period

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The period subgroup `Per(A) = {t : G | A + t = A}` of a finite subset of an
additive group, as an additive subgroup. -/
def periodSubgroup (A : Finset G) : AddSubgroup G where
  carrier := {t : G | A.image (fun a => a + t) = A}
  zero_mem' := by
    show A.image (fun a => a + 0) = A
    simp
  add_mem' := by
    intro s t hs ht
    show A.image (fun a => a + (s + t)) = A
    have hst : A.image (fun a => a + (s + t))
        = (A.image (fun a => a + t)).image (fun a => a + s) := by
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a + t, ⟨a, ha, rfl⟩, by abel⟩
      · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, ha, by abel⟩
    rw [hst, ht, hs]
  neg_mem' := by
    intro t ht
    show A.image (fun a => a + (-t)) = A
    have h1 : A.image (fun a => a + (-t))
        = (A.image (fun a => a + t)).image (fun a => a + (-t)) := by
      rw [ht]
    rw [h1, Finset.image_image]
    have hcomp : ((fun a : G => a + (-t)) ∘ (fun a : G => a + t)) = id := by
      ext a
      simp
    rw [hcomp, Finset.image_id]

lemma mem_periodSubgroup {A : Finset G} {t : G} :
    t ∈ periodSubgroup A ↔ A.image (fun a => a + t) = A := Iff.rfl

/-- If `t` is a period of `A` and `a ∈ A`, then `a + t ∈ A`. -/
lemma add_mem_of_mem_period {A : Finset G} {t : G} (ht : t ∈ periodSubgroup A)
    {a : G} (ha : a ∈ A) : a + t ∈ A := by
  have h : A.image (fun x => x + t) = A := ht
  rw [← h]
  exact Finset.mem_image.mpr ⟨a, ha, rfl⟩

/-- `Per(A)` seen as a `Finset`. -/
noncomputable def periodFinset (A : Finset G) : Finset G := by
  classical
  exact Finset.univ.filter (fun t => t ∈ periodSubgroup A)

lemma card_periodFinset (A : Finset G) :
    (periodFinset A).card = Nat.card (periodSubgroup A) := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_finset' (periodFinset A) (fun x => by simp [periodFinset])).symm

/-- Missing elements of `A - comp A` are exactly the periods of `A`. -/
lemma mem_sumset_self_compl_neg_iff (A : Finset G) (x : G) :
    x ∈ sumset A ((Finset.univ \ A).image Neg.neg) ↔
      x ∉ periodSubgroup A := by
  have h := missing_iff_affine_stabilizer A (Finset.univ \ A) rfl (AddEquiv.neg G) x
  have himg : A.image (fun a => x - (AddEquiv.neg G) a)
      = A.image (fun a => a + x) := by
    congr 1
    ext a
    simp [AddEquiv.neg_apply, sub_eq_add_neg, add_comm]
  rw [himg] at h
  constructor
  · intro hx hxH
    exact (h.mpr ((mem_periodSubgroup).mpr hxH)) hx
  · intro hx
    by_contra hnot
    exact hx ((mem_periodSubgroup).mpr (h.mp hnot))

/-- The cardinality of `A - comp A` is `|G| - |Per(A)|`. -/
lemma card_sumset_self_compl_neg (A : Finset G) :
    (sumset A ((Finset.univ \ A).image Neg.neg)).card =
      Fintype.card G - Nat.card (periodSubgroup A) := by
  have hset : sumset A ((Finset.univ \ A).image Neg.neg)
      = Finset.univ \ periodFinset A := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, periodFinset, Finset.mem_filter]
    exact mem_sumset_self_compl_neg_iff A x
  rw [hset, Finset.card_sdiff, Finset.inter_univ, card_periodFinset, Finset.card_univ]

end Period

section SmallQuotient

/-- In a cyclic group of order `q ∈ {2,4,6}`, no subset of size `q/2` has full doubling. -/
lemma no_half_doubling_small (q : ℕ) (hq : q = 2 ∨ q = 4 ∨ q = 6) :
    ∀ C : Finset (ZMod q), C.card = q / 2 → ∃ x : ZMod q, x ∉ sumset C C := by
  rcases hq with rfl | rfl | rfl <;> decide

end SmallQuotient

section PeriodBound

/-! **The period bound.**  For a half-sized set `A` with `A+A = univ`, the
quotient `G/Per(A)` has even order `q`.  Orders `2`, `4`, `6` are ruled out
by `no_half_doubling_small`, so `q ≥ 8` and `|Per(A)| ≤ k/4`. -/

/-- The period subgroup of a half-sized set `A ⊆ ZMod (2k)` with `A + A = G`
has cardinality at most `k/4`. -/
lemma card_periodSubgroup_le (k : ℕ) [NeZero (2 * k)]
    (A : Finset (ZMod (2 * k))) (hA : A.card = k)
    (hsum : sumset A A = Finset.univ) :
    4 * Nat.card (periodSubgroup A) ≤ k := by
  classical
  let H : AddSubgroup (ZMod (2 * k)) := periodSubgroup A
  let Q := ZMod (2 * k) ⧸ H
  let m : ℕ := Nat.card H
  let q : ℕ := Nat.card Q
  let C : Finset Q := A.image (fun a : ZMod (2 * k) => (a : Q))
  have hkpos : 0 < k := by
    have h : 2 * k ≠ 0 := NeZero.ne (2 * k)
    omega
  have hmpos : 0 < m := by
    haveI : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
    exact Nat.card_pos
  have hindex : H.index * m = 2 * k := by
    have h := H.index_mul_card
    rw [Nat.card_zmod] at h
    exact h
  have hqcard : q = H.index := (AddSubgroup.index_eq_card H).symm
  have hA_pre : A = Finset.univ.filter (fun x : ZMod (2 * k) => (x : Q) ∈ C) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    · intro hxc
      rcases Finset.mem_image.mp hxc with ⟨a, ha, hax⟩
      have hsub : x - a ∈ H := by
        rw [← QuotientAddGroup.eq_iff_sub_mem]
        exact hax.symm
      have hper : x - a ∈ periodSubgroup A := hsub
      have hmem : a + (x - a) ∈ A := add_mem_of_mem_period hper ha
      have heq : a + (x - a) = x := by abel
      rwa [heq] at hmem
  have hfib : ∀ y ∈ C,
      (A.filter (fun x : ZMod (2 * k) => (x : Q) = y)).card = m := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a0, ha0, rfl⟩
    have hset : A.filter (fun x : ZMod (2 * k) => (x : Q) = (a0 : Q))
        = (periodFinset A).image (fun t => a0 + t) := by
      ext x
      simp only [Finset.mem_filter, periodFinset, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hxA, hxQ⟩
        have hsub : x - a0 ∈ periodSubgroup A := by
          rw [← QuotientAddGroup.eq_iff_sub_mem]
          exact hxQ
        exact ⟨x - a0, hsub, by abel⟩
      · rintro ⟨t, htH, rfl⟩
        constructor
        · exact add_mem_of_mem_period htH ha0
        · rw [QuotientAddGroup.eq_iff_sub_mem]
          simpa using htH
    rw [hset, Finset.card_image_of_injective _ (fun x y h => add_left_cancel h)]
    exact card_periodFinset A
  have hAcount : A.card = C.card * m := by
    have hmap : Set.MapsTo (fun x : ZMod (2 * k) => (x : Q)) (A : Set _) (C : Set _) := by
      intro x hx
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    calc A.card = ∑ y ∈ C, (A.filter (fun x : ZMod (2 * k) => (x : Q) = y)).card :=
          Finset.card_eq_sum_card_fiberwise hmap
      _ = ∑ y ∈ C, m := Finset.sum_congr rfl (fun y hy => hfib y hy)
      _ = C.card * m := by
          rw [Finset.sum_const]
          simp
  have hk_eq : k = C.card * m := by
    rw [← hA]
    exact hAcount
  have hq_eq : q = 2 * C.card := by
    have hmul : H.index * m = (2 * C.card) * m := by
      calc H.index * m = 2 * k := hindex
        _ = 2 * (C.card * m) := by rw [hk_eq]
        _ = (2 * C.card) * m := by ring
    have hidxeq : H.index = 2 * C.card := Nat.mul_right_cancel hmpos hmul
    rw [hqcard, hidxeq]
  have hCC : sumset C C = Finset.univ := by
    ext y
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (s := H) y
    rw [← hx]
    have hxG : x ∈ sumset A A := by
      rw [hsum]
      exact Finset.mem_univ x
    rcases mem_sumset.mp hxG with ⟨a1, ha1, a2, ha2, heq⟩
    rw [mem_sumset]
    refine ⟨(a1 : Q), ?_, (a2 : Q), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨a1, ha1, rfl⟩
    · exact Finset.mem_image.mpr ⟨a2, ha2, rfl⟩
    · rw [← heq]
      simp
  have hcirc : IsAddCyclic Q := by
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_zsmul_surjective (G := ZMod (2 * k))
    refine ⟨(g : Q), fun y => ?_⟩
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (s := H) y
    obtain ⟨n, hn⟩ := hg x
    refine ⟨n, ?_⟩
    rw [← hx, ← hn]
    simp
  let e : ZMod q ≃+ Q := zmodAddCyclicAddEquiv hcirc
  let C' : Finset (ZMod q) := C.image (fun y : Q => e.symm y)
  have hC'card : C'.card = C.card := by
    exact Finset.card_image_of_injective _ e.symm.injective
  have hC'sum : sumset C' C' = Finset.univ := by
    ext z
    simp only [Finset.mem_univ, iff_true]
    have hz : e z ∈ sumset C C := by
      rw [hCC]
      exact Finset.mem_univ _
    rcases mem_sumset.mp hz with ⟨c1, hc1, c2, hc2, hc12⟩
    rw [mem_sumset]
    refine ⟨e.symm c1, ?_, e.symm c2, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨c1, hc1, rfl⟩
    · exact Finset.mem_image.mpr ⟨c2, hc2, rfl⟩
    · have hmap : e (e.symm c1 + e.symm c2) = e z := by
        rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
        exact hc12
      exact e.injective hmap
  have hqge : 8 ≤ q := by
    by_contra hnot
    have hqlt : q < 8 := by omega
    have hCpos : 0 < C.card := by
      have hApos : 0 < A.card := by rw [hA]; exact hkpos
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hApos
      exact Finset.card_pos.mpr ⟨(a : Q), Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
    have hcases : q = 2 ∨ q = 4 ∨ q = 6 := by omega
    have hC'card2 : C'.card = q / 2 := by
      rw [hC'card, hq_eq]
      exact (Nat.mul_div_right C.card (by norm_num)).symm
    obtain ⟨x, hx⟩ := no_half_doubling_small q hcases C' hC'card2
    exact hx (by rw [hC'sum]; exact Finset.mem_univ x)
  have hCcard_ge : 4 ≤ C.card := by omega
  have hle : 4 * m ≤ k := by
    calc 4 * m ≤ C.card * m := Nat.mul_le_mul hCcard_ge le_rfl
      _ = k := hk_eq.symm
  simpa [m, H] using hle

end PeriodBound

section Ruzsa

/-- Ruzsa-distance bound, one-sided form: if `|A| = |B| = k` and `A + A = ZMod (2k)`,
then `4 |A + B| ≥ 7k`. -/
theorem ruzsa_bound_add (k : ℕ) [NeZero (2 * k)]
    (A B : Finset (ZMod (2 * k))) (hA : A.card = k) (hB : B.card = k)
    (hsum : sumset A A = Finset.univ) :
    7 * k ≤ 4 * (sumset A B).card := by
  classical
  by_cases hAB : sumset A B = Finset.univ
  · rw [hAB, Finset.card_univ, ZMod.card]
    omega
  · have hex : ∃ lam, lam ∉ sumset A B := by
      by_contra h
      push Not at h
      exact hAB (Finset.eq_univ_of_forall h)
    obtain ⟨lam, hlam⟩ := hex
    let B' : Finset (ZMod (2 * k)) := B.image (fun b => lam - b)
    have hB'card : B'.card = k := by
      have hinj : Function.Injective (fun b : ZMod (2 * k) => lam - b) := by
        intro x y hxy
        have h2 : lam - (lam - x) = lam - (lam - y) := congrArg (fun z => lam - z) hxy
        simpa using h2
      rw [Finset.card_image_of_injective _ hinj]
      exact hB
    have hB'sub : B' ⊆ Finset.univ \ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hxA
      apply hlam
      rw [mem_sumset]
      exact ⟨lam - b, hxA, b, hb, by abel⟩
    have hcomplcard : (Finset.univ \ A).card = k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, ZMod.card, hA]
      omega
    have hB'eq : B' = Finset.univ \ A := by
      exact Finset.eq_of_subset_of_card_le hB'sub (by rw [hB'card, hcomplcard])
    have hsum_eq : sumset A B = (sumset A (B'.image Neg.neg)).image (fun x => lam + x) := by
      ext u
      constructor
      · intro hu
        rcases mem_sumset.mp hu with ⟨a, ha, b, hb, hab⟩
        rw [← hab]
        refine Finset.mem_image.mpr ⟨a - (lam - b), ?_, ?_⟩
        · rw [mem_sumset]
          refine ⟨a, ha, -(lam - b), ?_, ?_⟩
          · exact Finset.mem_image.mpr ⟨lam - b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, rfl⟩
          · abel
        · abel
      · intro hu
        rcases Finset.mem_image.mp hu with ⟨x, hx, hxu⟩
        rcases mem_sumset.mp hx with ⟨a, ha, y, hy, hay⟩
        rcases Finset.mem_image.mp hy with ⟨y', hy', hy'e⟩
        rcases Finset.mem_image.mp hy' with ⟨b, hb, hy'b⟩
        have hueq : u = a + b := by
          calc u = lam + x := hxu.symm
            _ = lam + (a + y) := by rw [← hay]
            _ = lam + (a + (-(lam - b))) := by rw [← hy'e, hy'b]
            _ = a + b := by abel
        rw [hueq, mem_sumset]
        exact ⟨a, ha, b, hb, rfl⟩
    have hcard_eq : (sumset A B).card = (sumset A (B'.image Neg.neg)).card := by
      rw [hsum_eq]
      exact Finset.card_image_of_injective _ (fun x y h => add_left_cancel h)
    have hformula : (sumset A B).card = 2 * k - Nat.card (periodSubgroup A) := by
      rw [hcard_eq, hB'eq, card_sumset_self_compl_neg, ZMod.card]
    have hle := card_periodSubgroup_le k A hA hsum
    rw [hformula]
    omega

/-! **The 7k/4 Ruzsa-distance bound.**  If `A+B` misses a point `λ`, then
`B = λ - comp A` and `A+B = λ + (A - comp A)`.  The period identity
`A - comp A = G \ Per(A)` then gives
`|A+B| = 2k - |Per(A)| ≥ 2k - k/4 = 7k/4`.  Replacing `B` by `-B` gives
the same bound for `A-B`. -/

/-- Sharp Ruzsa-distance bound: if `|A| = |B| = k` and `A + A = ZMod (2k)`,
then both `|A + B|` and `|A - B|` are at least `7k/4`. -/
theorem ruzsa_bound (k : ℕ) [NeZero (2 * k)]
    (A B : Finset (ZMod (2 * k))) (hA : A.card = k) (hB : B.card = k)
    (hsum : sumset A A = Finset.univ) :
    7 * k ≤ 4 * (sumset A B).card ∧
      7 * k ≤ 4 * (sumset A (B.image Neg.neg)).card := by
  constructor
  · exact ruzsa_bound_add k A B hA hB hsum
  · apply ruzsa_bound_add k A (B.image Neg.neg) hA _ hsum
    rw [Finset.card_image_of_injective _ (neg_injective)]
    exact hB

/-- Rational form of the sharp Ruzsa-distance bound. -/
theorem ruzsa_bound_rat (k : ℕ) [NeZero (2 * k)]
    (A B : Finset (ZMod (2 * k))) (hA : A.card = k) (hB : B.card = k)
    (hsum : sumset A A = Finset.univ) :
    (7 * k : ℚ) / 4 ≤ ((sumset A B).card : ℚ) ∧
      (7 * k : ℚ) / 4 ≤ ((sumset A (B.image Neg.neg)).card : ℚ) := by
  have h := ruzsa_bound k A B hA hB hsum
  constructor
  · have hq : (7 * k : ℚ) ≤ 4 * ((sumset A B).card : ℚ) := by exact_mod_cast h.1
    linarith
  · have hq : (7 * k : ℚ) ≤ 4 * ((sumset A (B.image Neg.neg)).card : ℚ) := by
      exact_mod_cast h.2
    linarith

end Ruzsa

end PuncturedIntervalSumsets

namespace PuncturedIntervalSumsets

section SharpConstruction

variable (h : ℕ) [NeZero (8 * h)]

/-- Reduction modulo `8` from `ZMod (8h)` to `ZMod 8`. -/
def rhoZMod8 : ZMod (8 * h) →+* ZMod 8 :=
  ZMod.castHom (dvd_mul_right 8 h) (ZMod 8)

lemma rhoZMod8_surjective : Function.Surjective (rhoZMod8 h) :=
  ZMod.castHom_surjective (dvd_mul_right 8 h)

/-- The fibre of the reduction map over `y ∈ ZMod 8`. -/
def rhoFiber (y : ZMod 8) : Finset (ZMod (8 * h)) :=
  Finset.univ.filter (fun x => rhoZMod8 h x = y)

lemma rhoFiber_card (y : ZMod 8) : (rhoFiber h y).card = h := by
  classical
  let d : ℕ := (rhoFiber h 0).card
  have hconst : ∀ y : ZMod 8, (rhoFiber h y).card = d := by
    intro y
    have hx : (0 : ZMod 8) ∈ Set.range (rhoZMod8 h) := ⟨0, by simp [rhoZMod8]⟩
    have hy : y ∈ Set.range (rhoZMod8 h) := rhoZMod8_surjective h y
    have h := AddMonoidHom.card_fiber_eq_of_mem_range (f := rhoZMod8 h) hx hy
    simpa [rhoFiber, d] using h.symm
  have htotal : ∑ y : ZMod 8, (rhoFiber h y).card = 8 * h := by
    have hc := Finset.card_eq_sum_card_fiberwise
      (f := fun x : ZMod (8 * h) => rhoZMod8 h x)
      (s := Finset.univ) (t := Finset.univ)
      (by intro x _; exact Finset.mem_univ _)
    rw [Finset.card_univ, ZMod.card] at hc
    simp only [rhoFiber]
    exact hc.symm
  have hsumd : ∑ y : ZMod 8, (rhoFiber h y).card = 8 * d := by
    calc ∑ y : ZMod 8, (rhoFiber h y).card = ∑ _y : ZMod 8, d :=
          Finset.sum_congr rfl (fun y _ => hconst y)
      _ = 8 * d := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card]
          simp
  have h8 : 8 * d = 8 * h := by rw [← hsumd, htotal]
  have hd : d = h := Nat.mul_left_cancel (by norm_num) h8
  rw [hconst y, hd]

/-- The number of elements of `ZMod (8h)` whose reduction mod `8` lies in `D`. -/
lemma preimage_card (D : Finset (ZMod 8)) :
    (Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ D)).card = D.card * h := by
  classical
  have hsum := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (ZMod (8 * h))) D (fun x => rhoZMod8 h x)
  rw [← hsum]
  calc ∑ j ∈ D, #({i ∈ Finset.univ | rhoZMod8 h i = j})
      = ∑ j ∈ D, h := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simpa [rhoFiber] using rhoFiber_card h j
    _ = D.card * h := by
        rw [Finset.sum_const]
        simp

/-- Under a surjective additive map, the sumset of two preimages is the preimage of the sumset. -/
lemma preimage_sumset (D1 D2 : Finset (ZMod 8)) :
    sumset (Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ D1))
           (Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ D2))
      = Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ sumset D1 D2) := by
  classical
  ext x
  have hL : x ∈ sumset (Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ D1))
           (Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ D2)) ↔
      ∃ a ∈ Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ D1),
        ∃ b ∈ Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ D2),
          a + b = x := mem_sumset
  have hR : x ∈ Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ sumset D1 D2) ↔
      ∃ c1 ∈ D1, ∃ c2 ∈ D2, c1 + c2 = rhoZMod8 h x := by
    simp [mem_sumset]
  rw [hL, hR]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    refine ⟨rhoZMod8 h a, ha, rhoZMod8 h b, hb, ?_⟩
    rw [← hab]
    exact (map_add (rhoZMod8 h) a b).symm
  · rintro ⟨c1, hc1, c2, hc2, hc12⟩
    obtain ⟨a, ha⟩ := rhoZMod8_surjective h c1
    obtain ⟨b, hb⟩ := rhoZMod8_surjective h c2
    refine ⟨a, ?_, b + (x - (a + b)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ha]
      exact hc1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hzero : rhoZMod8 h (x - (a + b)) = 0 := by
        rw [map_sub, map_add, ha, hb, ← hc12, sub_self]
      rw [map_add, hb, hzero, add_zero]
      exact hc2
    · abel

/-- Negation of a preimage is the preimage of the negated set. -/
lemma preimage_neg (D : Finset (ZMod 8)) :
    (Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ D)).image Neg.neg
      = Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ D.image Neg.neg) := by
  classical
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, hyx⟩
    refine ⟨rhoZMod8 h y, hy, ?_⟩
    rw [← hyx]
    exact (map_neg (rhoZMod8 h) y).symm
  · rintro ⟨c, hc, hcx⟩
    refine ⟨-x, ?_, by simp⟩
    rw [map_neg]
    rw [← hcx]
    simpa using hc

/-! The extremal set `C = {0,1,2,5}` in `Z/8Z`: `C+C = Z/8Z`, while
`C - comp C` and `C + comp C` miss only `0` and `2`, respectively. -/

/-- The extremal subset `C = {0,1,2,5}` of `ZMod 8`. -/
def C8 : Finset (ZMod 8) := {0, 1, 2, 5}

lemma C8_card : C8.card = 4 := by decide

lemma C8_add : sumset C8 C8 = Finset.univ := by decide

lemma C8_compl_card : (Finset.univ \ C8).card = 4 := by decide

lemma C8_sub_compl :
    sumset C8 ((Finset.univ \ C8).image Neg.neg) =
      Finset.univ \ ({0} : Finset (ZMod 8)) := by decide

lemma C8_add_compl :
    sumset C8 (Finset.univ \ C8) = Finset.univ \ ({2} : Finset (ZMod 8)) := by decide

lemma C8_sdiff_zero_card : (Finset.univ \ ({0} : Finset (ZMod 8))).card = 7 := by decide

lemma C8_sdiff_two_card : (Finset.univ \ ({2} : Finset (ZMod 8))).card = 7 := by decide

/-- The sharpness construction: for `k = 4h` there are `A, B ⊆ ZMod (8h)` with
`|A| = |B| = k`, `A + A = ZMod (8h)`, `|A + B| = 7k/4` and `|A - B| = 7k/4`. -/
theorem ruzsa_bound_sharp (h : ℕ) [NeZero (8 * h)] :
    ∃ A B : Finset (ZMod (8 * h)),
      A.card = 4 * h ∧ B.card = 4 * h ∧
      sumset A A = Finset.univ ∧
      (sumset A B).card = 7 * h ∧
      (sumset A (B.image Neg.neg)).card = 7 * h := by
  classical
  let A : Finset (ZMod (8 * h)) :=
    Finset.univ.filter (fun x => rhoZMod8 h x ∈ C8)
  let B : Finset (ZMod (8 * h)) := (Finset.univ \ A).image Neg.neg
  have hAcard : A.card = 4 * h := by
    change (Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ C8)).card = 4 * h
    rw [preimage_card h C8, C8_card]
  have hcomp : Finset.univ \ A =
      Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ Finset.univ \ C8) := by
    ext x
    simp [A]
  have hBcard : B.card = 4 * h := by
    change ((Finset.univ \ A).image Neg.neg).card = 4 * h
    rw [Finset.card_image_of_injective _ (neg_injective (G := ZMod (8 * h))), hcomp,
      preimage_card h (Finset.univ \ C8), C8_compl_card]
  have hAA : sumset A A = Finset.univ := by
    change sumset (Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ C8))
        (Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ C8)) = Finset.univ
    rw [preimage_sumset h C8 C8, C8_add]
    ext x
    simp
  have hABeq : sumset A B =
      Finset.univ.filter (fun x : ZMod (8 * h) =>
        rhoZMod8 h x ∈ Finset.univ \ ({0} : Finset (ZMod 8))) := by
    have hBpre : B = Finset.univ.filter (fun x : ZMod (8 * h) =>
        rhoZMod8 h x ∈ (Finset.univ \ C8).image Neg.neg) := by
      change ((Finset.univ \ A).image Neg.neg) = _
      rw [hcomp]
      exact preimage_neg h (Finset.univ \ C8)
    rw [hBpre]
    change sumset (Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ C8))
        (Finset.univ.filter (fun x : ZMod (8 * h) =>
          rhoZMod8 h x ∈ (Finset.univ \ C8).image Neg.neg)) = _
    rw [preimage_sumset h C8 ((Finset.univ \ C8).image Neg.neg), C8_sub_compl]
  have hABcard : (sumset A B).card = 7 * h := by
    rw [hABeq, preimage_card h (Finset.univ \ ({0} : Finset (ZMod 8))), C8_sdiff_zero_card]
  have hBB : B.image Neg.neg = Finset.univ \ A := by
    change (((Finset.univ \ A).image Neg.neg).image Neg.neg) = Finset.univ \ A
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
      have hxz : x = z := by
        calc x = -y := hyx.symm
          _ = -(-z) := by rw [hzy]
          _ = z := neg_neg z
      rw [hxz]
      exact hz
    · intro hx
      exact ⟨-x, ⟨x, hx, rfl⟩, by simp⟩
  have hAB2eq : sumset A (B.image Neg.neg) =
      Finset.univ.filter (fun x : ZMod (8 * h) =>
        rhoZMod8 h x ∈ Finset.univ \ ({2} : Finset (ZMod 8))) := by
    rw [hBB, hcomp]
    change sumset (Finset.univ.filter (fun x : ZMod (8 * h) => rhoZMod8 h x ∈ C8))
        (Finset.univ.filter (fun x : ZMod (8 * h) =>
          rhoZMod8 h x ∈ Finset.univ \ C8)) = _
    rw [preimage_sumset h C8 (Finset.univ \ C8), C8_add_compl]
  have hAB2card : (sumset A (B.image Neg.neg)).card = 7 * h := by
    rw [hAB2eq, preimage_card h (Finset.univ \ ({2} : Finset (ZMod 8))), C8_sdiff_two_card]
  exact ⟨A, B, hAcard, hBcard, hAA, hABcard, hAB2card⟩

end SharpConstruction

end PuncturedIntervalSumsets

namespace PuncturedIntervalSumsets

section Transfer

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H]

/-- A sumset commutes with an additive equivalence. -/
lemma sumset_image_addEquiv (e : G ≃+ H) (A B : Finset G) :
    sumset (A.image e) (B.image e) = (sumset A B).image e := by
  classical
  ext y
  rw [mem_sumset, Finset.mem_image]
  constructor
  · rintro ⟨a', ha', b', hb', hab⟩
    rcases Finset.mem_image.mp ha' with ⟨a, ha, ha'⟩
    rcases Finset.mem_image.mp hb' with ⟨b, hb, hb'⟩
    refine ⟨a + b, ?_, ?_⟩
    · rw [mem_sumset]
      exact ⟨a, ha, b, hb, rfl⟩
    · rw [map_add, ha', hb']
      exact hab
  · rintro ⟨x, hx, rfl⟩
    rcases mem_sumset.mp hx with ⟨a, ha, b, hb, hab⟩
    refine ⟨e a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      e b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, ?_⟩
    rw [← hab]
    exact (map_add e a b).symm

/-- An additive equivalence maps `univ` onto `univ`. -/
lemma image_univ_addEquiv (e : G ≃+ H) :
    (Finset.univ : Finset G).image e = Finset.univ := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun _ => trivial, fun _ => e.surjective x⟩

/-! **Sharpness for every `k` divisible by `4`.**  Transport the `Z/8` model
along the additive equivalence `ZMod (8h) ≃+ ZMod (2k)` when `k = 4h`. -/

/-- Sharpness for every `k` divisible by `4`: writing `k = 4h`, the constant `7/4`
is attained in `ZMod (2k)`. -/
theorem ruzsa_bound_sharp_k (k : ℕ) [NeZero (2 * k)] (h : ℕ) (hk : k = 4 * h) :
    ∃ A B : Finset (ZMod (2 * k)),
      A.card = k ∧ B.card = k ∧
      sumset A A = Finset.univ ∧
      4 * (sumset A B).card = 7 * k ∧
      4 * (sumset A (B.image Neg.neg)).card = 7 * k := by
  have h2 : 2 * k = 8 * h := by rw [hk]; ring
  haveI : NeZero (8 * h) := ⟨by rw [← h2]; exact NeZero.ne (2 * k)⟩
  obtain ⟨A, B, hAc, hBc, hAA, hAB, hAB2⟩ := ruzsa_bound_sharp h
  let e : ZMod (2 * k) ≃+ ZMod (8 * h) := (ZMod.ringEquivCongr h2).toAddEquiv
  let A' : Finset (ZMod (2 * k)) := A.image (fun x => e.symm x)
  let B' : Finset (ZMod (2 * k)) := B.image (fun x => e.symm x)
  have hA'card : A'.card = 4 * h := by
    change (A.image (fun x => e.symm x)).card = 4 * h
    rw [Finset.card_image_of_injective _ e.symm.injective]
    exact hAc
  have hB'card : B'.card = 4 * h := by
    change (B.image (fun x => e.symm x)).card = 4 * h
    rw [Finset.card_image_of_injective _ e.symm.injective]
    exact hBc
  have hAA' : sumset A' A' = Finset.univ := by
    change sumset (A.image (fun x => e.symm x)) (A.image (fun x => e.symm x)) = Finset.univ
    rw [sumset_image_addEquiv e.symm A A, hAA, image_univ_addEquiv e.symm]
  have hAB' : (sumset A' B').card = 7 * h := by
    change (sumset (A.image (fun x => e.symm x)) (B.image (fun x => e.symm x))).card = 7 * h
    rw [sumset_image_addEquiv e.symm A B,
      Finset.card_image_of_injective _ e.symm.injective, hAB]
  have hB'neg : B'.image Neg.neg = (B.image Neg.neg).image (fun x => e.symm x) := by
    change (B.image (fun x => e.symm x)).image Neg.neg = _
    rw [Finset.image_image, Finset.image_image]
    congr 1
    ext b
    exact (map_neg e.symm b).symm
  have hAB2' : (sumset A' (B'.image Neg.neg)).card = 7 * h := by
    rw [hB'neg]
    change (sumset (A.image (fun x => e.symm x))
      ((B.image Neg.neg).image (fun x => e.symm x))).card = 7 * h
    rw [sumset_image_addEquiv e.symm A (B.image Neg.neg),
      Finset.card_image_of_injective _ e.symm.injective, hAB2]
  refine ⟨A', B', ?_, ?_, hAA', ?_, ?_⟩
  · rw [hA'card, hk]
  · rw [hB'card, hk]
  · rw [hAB', hk]
    ring
  · rw [hAB2', hk]
    ring

end Transfer

end PuncturedIntervalSumsets


/-!
# Chapter 21. Exact additive energy of single-hole antipodal sets

*Source: second block of `PuncturedIntervalRepairs.lean`.*

For a single hole `H = {h}` the reflection `e_{k-1,-1}` identifies `A_{h}`
with `A_{k-1-h}`.  Writing `r = min(h, k-1-h)`, the additive energy is

  E(A_{h}, A_{h}) = 2/3 k³ + (1/3 - 8r)k + 8r² + 24r.

The proof evaluates `∑_d (k - ∂_{A_{h}}(d))²` from the three-range boundary
formula and the standard sums of squares.
-/

/-! ## Reflection symmetry and the energy polynomial -/

namespace PuncturedIntervalSumsets

open Finset
open scoped BigOperators

lemma repair_fourierSum_neg_image {n : ℕ} [NeZero n]
    (A : Finset (ZMod n)) (ξ : ZMod n) :
    fourierSum (A.image Neg.neg) ξ = fourierSum A (-ξ) := by
  classical
  rw [fourierSum, Finset.sum_image]
  · simp only [neg_mul, ← mul_neg, fourierSum]
  · intro a ha b hb hab
    exact neg_injective hab

lemma repair_energy_neg_right {n : ℕ} [NeZero n]
    (A : Finset (ZMod n)) :
    additiveEnergy A A = additiveEnergy A (A.image Neg.neg) := by
  rw [additiveEnergy_eq_fourier, additiveEnergy_eq_fourier]
  congr 1
  apply Finset.sum_congr rfl
  intro ξ hξ
  rw [repair_fourierSum_neg_image]
  simp only [Complex.normSq_eq_norm_sq, repair_norm_fourierSum_neg]

lemma repair_representation_neg {n : ℕ} [NeZero n]
    (A : Finset (ZMod n)) (d : ZMod n) :
    representationCount A (A.image Neg.neg) d =
      (A.filter fun a => a - d ∈ A).card := by
  classical
  unfold representationCount
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hb
    apply Finset.mem_filter.mpr
    refine ⟨ha, ?_⟩
    have he : p.1 - d = b := by rw [← hd, ← hbe]; abel
    rwa [he]
  · intro p hp q hq hpq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    apply Prod.ext hpq
    rw [hpq] at hp'
    exact add_left_cancel (hp'.trans hq'.symm)
  · intro a ha
    obtain ⟨ha, had⟩ := Finset.mem_filter.mp ha
    refine ⟨(a, d - a), ?_, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨ha, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨a - d, had, by abel_nf⟩
    · change a + (d - a) = d
      abel

lemma repair_energy_boundary {n : ℕ} [NeZero n]
    (A : Finset (ZMod n)) :
    additiveEnergy A A =
      ∑ d : ZMod n, ((A.card : ℝ) - (boundary A d : ℝ)) ^ 2 := by
  rw [repair_energy_neg_right, additiveEnergy]
  apply Finset.sum_congr rfl
  intro d hd
  rw [repair_representation_neg]
  congr 1
  have h := Finset.card_filter_add_card_filter_not (s := A) (fun a => a - d ∈ A)
  have hR : ((A.filter fun a => a - d ∈ A).card : ℝ) +
      (boundary A d : ℝ) = (A.card : ℝ) := by exact_mod_cast h
  linarith

lemma repair_energy_reflection {n : ℕ} [NeZero n]
    (A : Finset (ZMod n)) (u : ZMod n) :
    additiveEnergy (A.image fun x => u - x) (A.image fun x => u - x) =
      additiveEnergy A A := by
  rw [additiveEnergy_eq_fourier, additiveEnergy_eq_fourier]
  congr 1
  apply Finset.sum_congr rfl
  intro ξ hξ
  have h := repair_fourierSum_affine A (-1) u ξ
  simp only [Units.val_neg, Units.val_one, neg_one_mul] at h
  have he : (fun x : ZMod n => -x + u) = (fun x => u - x) := by
    funext x
    abel
  rw [he] at h
  rw [h]
  simp only [Complex.normSq_eq_norm_sq, norm_mul, norm_stdAddChar,
    one_mul, repair_norm_fourierSum_neg]

lemma repair_sum_zmod {n : ℕ} [NeZero n] (f : ZMod n → ℝ) :
    (∑ z : ZMod n, f z) = ∑ i ∈ Finset.range n, f (i : ZMod n) := by
  classical
  symm
  apply Finset.sum_bij (fun (i : ℕ) _ => (i : ZMod n))
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj hij
    have he := congrArg ZMod.val hij
    simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] using he
  · intro z hz
    exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
  · intro i hi
    rfl

lemma repair_sum_even_zmod {k : ℕ} [NeZero (2 * k)]
    (hk : 0 < k) (f : ZMod (2 * k) → ℝ) (hf : ∀ z, f (-z) = f z) :
    (∑ z : ZMod (2 * k), f z) = f 0 + f (k : ZMod (2 * k)) +
      2 * ∑ i ∈ Finset.range (k - 1), f ((i + 1 : ℕ) : ZMod (2 * k)) := by
  rw [repair_sum_zmod]
  conv_lhs => arg 1; rw [show 2 * k = k + k from by omega]
  rw [Finset.sum_range_add]
  have hr : (∑ i ∈ Finset.range k, f ((k + i : ℕ) : ZMod (2 * k))) =
      ∑ i ∈ Finset.range k, f ((i + 1 : ℕ) : ZMod (2 * k)) := by
    rw [← Finset.sum_range_reflect (fun i => f ((k + i : ℕ) : ZMod (2 * k))) k]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have he : ((k + (k - 1 - i) : ℕ) : ZMod (2 * k)) =
        -((i + 1 : ℕ) : ZMod (2 * k)) := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [← Nat.cast_add, show k + (k - 1 - i) + (i + 1) = 2 * k from by omega]
      exact ZMod.natCast_self _
    rw [he, hf]
  rw [hr]
  have hk' : k - 1 + 1 = k := by omega
  have h₁ := Finset.sum_range_succ' (fun i => f (i : ZMod (2 * k))) (k - 1)
  have h₂ := Finset.sum_range_succ (fun i => f ((i + 1 : ℕ) : ZMod (2 * k))) (k - 1)
  rw [hk'] at h₁ h₂
  simp only [Nat.cast_zero] at h₁
  rw [h₁, h₂]
  ring

lemma repair_sum_linear (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma repair_sum_squares (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma repair_sum_initial {h N : ℕ} (hh : h ≤ N) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range N, if i < h then f i else 0) =
      ∑ i ∈ Finset.range h, f i := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma repair_sum_affine (n : ℕ) (a b : ℝ) :
    (∑ i ∈ Finset.range n, (a * (i : ℝ) + b)) =
      a * ((n : ℝ) * ((n : ℝ) - 1) / 2) + (n : ℝ) * b := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, repair_sum_linear]
  simp

lemma repair_baseline_sum (k : ℕ) (hk : 0 < k) :
    3 * ((k : ℝ) ^ 2 + 2 *
      ∑ i ∈ Finset.range (k - 1), ((k : ℝ) - ((i + 1 : ℕ) : ℝ)) ^ 2) =
      2 * (k : ℝ) ^ 3 + k := by
  have ht (i : ℕ) : ((k : ℝ) - ((i + 1 : ℕ) : ℝ)) ^ 2 =
      ((k : ℝ) - 1) ^ 2 - (2 * ((k : ℝ) - 1)) * (i : ℝ) + (i : ℝ) ^ 2 := by
    push_cast
    ring
  simp_rw [ht]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    repair_sum_linear, repair_sum_squares]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ k)]
  norm_num
  ring

lemma repair_single_hole_energy_term {k h i : ℕ} [NeZero (2 * k)]
    (hh : 1 ≤ h) (hhK : 2 * h < k) (hi : i < k - 1) :
    ((k : ℝ) - (boundary (swappedHoles k {h}) ((i + 1 : ℕ) : ZMod (2 * k)) : ℝ)) ^ 2 =
      ((k : ℝ) - ((i + 1 : ℕ) : ℝ)) ^ 2 +
      (if i < h then 4 * (i : ℝ) + (8 - 4 * (k : ℝ)) else 0) +
      (if k - 1 - 1 - i < h then 4 * ((k - 1 - 1 - i : ℕ) : ℝ) + 8 else 0) := by
  rw [boundary_swappedHoles_singleton_piecewise hh hhK (by omega) (by omega)]
  by_cases hih : i < h
  · rw [if_pos (by omega : i + 1 ≤ h), if_pos hih,
      if_neg (by omega : ¬ k - 1 - 1 - i < h)]
    push_cast
    ring
  · rw [if_neg (by omega : ¬ i + 1 ≤ h), if_neg hih]
    by_cases hmid : i + 1 + h < k
    · rw [if_pos hmid, if_neg (by omega : ¬ k - 1 - 1 - i < h)]
      ring
    · rw [if_neg hmid, if_pos (by omega : k - 1 - 1 - i < h)]
      have hj : ((k - 1 - 1 - i : ℕ) : ℝ) = (k : ℝ) - 2 - (i : ℝ) := by
        rw [Nat.cast_sub (by omega : i ≤ k - 1 - 1),
          Nat.cast_sub (by omega : 1 ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k)]
        norm_num
        ring
      rw [hj, Nat.cast_sub (by omega : 2 ≤ i + 1)]
      push_cast
      ring

lemma repair_additiveEnergy_singleHole_left {k h : ℕ} [NeZero (2 * k)]
    (hh : 1 ≤ h) (hhK : 2 * h < k) :
    3 * additiveEnergy (swappedHoles k {h}) (swappedHoles k {h}) =
      2 * (k : ℝ) ^ 3 + (1 - 24 * (h : ℝ)) * k + 24 * (h : ℝ) ^ 2 + 72 * h := by
  have hk : 0 < k := by omega
  have hhk : h < k := by omega
  have hcard : (swappedHoles k {h}).card = k :=
    card_swappedHoles (by simpa using hhk)
  have he := repair_energy_boundary (swappedHoles k {h})
  rw [hcard, repair_sum_even_zmod hk _ (fun d => by rw [boundary_neg])] at he
  rw [boundary_zero, boundary_swappedHoles_singleton_antipodal hhk] at he
  simp only [Nat.cast_zero, sub_zero, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at he
  have hs : (∑ i ∈ Finset.range (k - 1),
      ((k : ℝ) - (boundary (swappedHoles k {h}) ((i + 1 : ℕ) : ZMod (2 * k)) : ℝ)) ^ 2) =
      (∑ i ∈ Finset.range (k - 1), ((k : ℝ) - ((i + 1 : ℕ) : ℝ)) ^ 2) +
      (∑ i ∈ Finset.range h, (4 * (i : ℝ) + (8 - 4 * (k : ℝ)))) +
      (∑ i ∈ Finset.range h, (4 * (i : ℝ) + 8)) := by
    calc
      _ = ∑ i ∈ Finset.range (k - 1),
          (((k : ℝ) - ((i + 1 : ℕ) : ℝ)) ^ 2 +
          (if i < h then 4 * (i : ℝ) + (8 - 4 * (k : ℝ)) else 0) +
          (if k - 1 - 1 - i < h then 4 * ((k - 1 - 1 - i : ℕ) : ℝ) + 8 else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact repair_single_hole_energy_term hh hhK (Finset.mem_range.mp hi)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          repair_sum_initial (by omega : h ≤ k - 1)]
        rw [Finset.sum_range_reflect (fun i => if i < h then 4 * (i : ℝ) + 8 else 0) (k - 1),
          repair_sum_initial (by omega : h ≤ k - 1)]
  rw [hs, repair_sum_affine, repair_sum_affine] at he
  have hb := repair_baseline_sum k hk
  linear_combination 3 * he + hb

/-! **Symmetric single-hole energy.**  Reflection identifies `A_{h}` with
`A_{k-1-h}`, so the energy depends only on `r = min(h, k-1-h)`.  Evaluating
`∑_d (k - ∂_{A_{h}}(d))²` from the three-range boundary formula and the
standard sum of squares gives the displayed cubic polynomial. -/

/-- Full original hole range, with the necessary reflection-symmetric parameter. -/
theorem additiveEnergy_singleHole
    (k h : ℕ) [NeZero (2 * k)] (hk : 3 ≤ k)
    (hh1 : 1 ≤ h) (hh2 : h ≤ k - 2) :
    let r := min h (k - 1 - h)
    3 * additiveEnergy (swappedHoles k {h}) (swappedHoles k {h}) =
      2 * (k : ℝ) ^ 3 + (1 - 24 * (r : ℝ)) * k + 24 * (r : ℝ) ^ 2 + 72 * r := by
  dsimp only
  by_cases hhK : 2 * h < k
  · rw [min_eq_left (by omega : h ≤ k - 1 - h)]
    exact repair_additiveEnergy_singleHole_left hh1 hhK
  · rw [min_eq_right (by omega : k - 1 - h ≤ h)]
    have he := repair_energy_reflection (swappedHoles k {h}) ((k - 1 : ℕ) : ZMod (2 * k))
    rw [reflected_singleHole hh1 hh2] at he
    rw [← he]
    exact repair_additiveEnergy_singleHole_left (by omega) (by omega)

end PuncturedIntervalSumsets


/-!
# Chapter 22. Endpoint representation bounds for the special set

*Source module: `PuncturedIntervalEndpoint.lean`.*

For the special set `A = A_{2}` we have `comp A = A + k` and `v·k = k` for
every unit `v`.  If a representation count `r_v(λ)` were `0` or `k`, then
`A` would have a nontrivial affine stabilizer with linear part `-v`.  The
single-hole classification excludes this for `k ≥ 8` and `v ≠ -1`, hence
`1 ≤ r_v(λ) ≤ k - 1` and `|r_v(λ) - k/2| ≤ k/2 - 1`.  The local
swapped-set construction from Chapter 8 reduces the endpoint bounds to the
single-hole rigidity proved in Chapter 16.
-/


set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PuncturedIntervalSumsets

variable {k : ℕ} [NeZero (2 * k)]

lemma subset_two_range (hk : 8 ≤ k) : ({2} : Finset ℕ) ⊆ Finset.range k := by
  intro x hx
  simp only [Finset.mem_singleton] at hx
  subst x
  exact Finset.mem_range.mpr (by omega)

lemma special_rep_count_pos_of_ne_neg_one (hk : 8 ≤ k)
    (v : (ZMod (2 * k))ˣ) (hv : v ≠ -1) (lam : ZMod (2 * k)) :
    0 < representationCount (swappedHoles k {2}) (dilatedCompl (swappedHoles k {2}) v) lam := by
  classical
  let A : Finset (ZMod (2 * k)) := swappedHoles k {2}
  let e : ZMod (2 * k) ≃+ ZMod (2 * k) := ZModInstantiation.mulUnitAddEquiv v
  by_contra hpos
  have hzero : representationCount A (dilatedCompl A v) lam = 0 := Nat.eq_zero_of_not_pos hpos
  have hnotmem : lam ∉ sumset A (dilatedCompl A v) := by
    rw [mem_sumset_iff_representationCount_pos]
    omega
  have hnotmem' : lam ∉ sumset A (Aᶜ.image e) := by
    simpa [A, dilatedCompl, e, ZModInstantiation.mulUnitAddEquiv] using hnotmem
  have hC : Aᶜ = Finset.univ \ A := rfl
  have hfix : A.image (fun a => lam - e a) = A :=
    (missing_iff_affine_stabilizer A Aᶜ hC e lam).mp hnotmem'
  have hfun : (fun a : ZMod (2 * k) => lam - e a) =
      (fun a : ZMod (2 * k) => (((-v : (ZMod (2 * k))ˣ) : ZMod (2 * k)) * a + lam)) := by
    funext a
    simp [e, ZModInstantiation.mulUnitAddEquiv]
    ring
  have hA' : A.image (fun a : ZMod (2 * k) =>
      (((-v : (ZMod (2 * k))ˣ) : ZMod (2 * k)) * a + lam)) = A := by
    rw [← hfun]
    exact hfix
  have hstab : ((-v : (ZMod (2 * k))ˣ) = 1) ∧ lam = 0 :=
    affine_stabilizer_special_eq_id hk (-v) lam (by simpa [A] using hA')
  have hvneg : v = -1 := by
    have := congrArg Neg.neg hstab.1
    simpa using this
  exact hv hvneg

end PuncturedIntervalSumsets

namespace PuncturedIntervalSumsets

variable {k : ℕ} [NeZero (2 * k)]

lemma representationCount_le_card_left (A B : Finset (ZMod (2 * k))) (lam : ZMod (2 * k)) :
    representationCount A B lam ≤ A.card := by
  classical
  let P : Finset ((ZMod (2 * k)) × (ZMod (2 * k))) :=
    (A ×ˢ B).filter (fun p => p.1 + p.2 = lam)
  have hP : representationCount A B lam = P.card := by rfl
  have hinj : Set.InjOn Prod.fst (P : Set ((ZMod (2 * k)) × (ZMod (2 * k)))) := by
    intro p hp q hq hpq
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
    rcases p with ⟨a, b⟩
    rcases q with ⟨a', b'⟩
    simp only at hpq
    subst a'
    have hb : a + b = a + b' := hp.2.trans hq.2.symm
    have hbeq : b = b' := add_left_cancel hb
    subst b'
    rfl
  have hcardimg : (P.image Prod.fst).card = P.card :=
    Finset.card_image_of_injOn hinj
  have hsub : P.image Prod.fst ⊆ A := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [hP, ← hcardimg]
  exact Finset.card_le_card hsub

lemma dilatedCompl_special_eq_shift (hk : 8 ≤ k) (v : (ZMod (2 * k))ˣ) :
    dilatedCompl (swappedHoles k {2}) v =
      ((swappedHoles k {2}).image (fun a => (v : ZMod (2 * k)) * a)).image
        (fun y => y + (k : ZMod (2 * k))) := by
  classical
  let A : Finset (ZMod (2 * k)) := swappedHoles k {2}
  have hH := subset_two_range hk
  change Aᶜ.image (fun a => (v : ZMod (2 * k)) * a) =
      (A.image (fun a => (v : ZMod (2 * k)) * a)).image (fun y => y + (k : ZMod (2 * k)))
  rw [comp_swappedHoles_eq_shift (k := k) {2} hH]
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext a
  dsimp
  rw [mul_add, unit_mul_k_eq_k]

lemma special_rep_count_lt_card_of_ne_neg_one (hk : 8 ≤ k)
    (v : (ZMod (2 * k))ˣ) (hv : v ≠ -1) (lam : ZMod (2 * k)) :
    representationCount (swappedHoles k {2}) (dilatedCompl (swappedHoles k {2}) v) lam < k := by
  classical
  let A : Finset (ZMod (2 * k)) := swappedHoles k {2}
  let B : Finset (ZMod (2 * k)) := dilatedCompl A v
  change representationCount A B lam < k
  have hAcard : A.card = k := card_swappedHoles (k := k) (H := {2}) (subset_two_range hk)
  have hBcard : B.card = A.card := by
    dsimp [B, A]
    exact card_dilatedCompl_half (swappedHoles k {2}) v (by rw [hAcard])
  have hle : representationCount A B lam ≤ A.card := representationCount_le_card_left A B lam
  by_contra hnot
  have hrep : representationCount A B lam = A.card := by omega
  have hreflect : B = A.image (fun a => lam - a) :=
    reflection_eq_of_repCount_eq_card hBcard hrep
  have hreflA : B.image (fun b => lam - b) = A := by
    rw [hreflect, Finset.image_image]
    convert Finset.image_id (s := A) using 2
    funext a
    simp
  have hBshift : B = ((A.image (fun a => (v : ZMod (2 * k)) * a)).image
      (fun y => y + (k : ZMod (2 * k)))) := by
    dsimp [B, A]
    exact dilatedCompl_special_eq_shift hk v
  have hAaff : A.image (fun a : ZMod (2 * k) =>
      (((-v : (ZMod (2 * k))ˣ) : ZMod (2 * k)) * a + (lam - (k : ZMod (2 * k))))) = A := by
    have h := hreflA
    rw [hBshift] at h
    rw [Finset.image_image, Finset.image_image] at h
    -- h : A.image (fun a => lam - ((v*a)+k)) = A
    convert h using 2
    funext a
    simp
    ring
  have hstab : ((-v : (ZMod (2 * k))ˣ) = 1) ∧ lam - (k : ZMod (2 * k)) = 0 :=
    affine_stabilizer_special_eq_id hk (-v) (lam - (k : ZMod (2 * k)))
      (by simpa [A] using hAaff)
  have hvneg : v = -1 := by
    have := congrArg Neg.neg hstab.1
    simpa using this
  exact hv hvneg

end PuncturedIntervalSumsets

namespace PuncturedIntervalSumsets

variable {k : ℕ} [NeZero (2 * k)]

/-! **The endpoint representation theorem.**  For `k ≥ 8`, the special set
`A = A_{2}`, every unit `v ≠ -1`, and every residue `λ`,
`1 ≤ r_v(λ) ≤ k-1`.  The bounds are the two stabilizer contradictions; the
equivalent Fourier error estimate is `|r_v(λ) - k/2| ≤ k/2 - 1`. -/

/-- Endpoint representation bounds for the principal special set. -/
theorem special_representationCount_endpoint (hk : 8 ≤ k)
    (v : (ZMod (2 * k))ˣ) (hv : v ≠ -1) (lam : ZMod (2 * k)) :
    1 ≤ representationCount (swappedHoles k {2}) (dilatedCompl (swappedHoles k {2}) v) lam ∧
      representationCount (swappedHoles k {2}) (dilatedCompl (swappedHoles k {2}) v) lam ≤ k - 1 := by
  have hpos := special_rep_count_pos_of_ne_neg_one hk v hv lam
  have hlt := special_rep_count_lt_card_of_ne_neg_one hk v hv lam
  omega

/-- Real form of the endpoint Fourier error bound. -/
theorem special_endpoint_error_bound (hk : 8 ≤ k)
    (v : (ZMod (2 * k))ˣ) (hv : v ≠ -1) (lam : ZMod (2 * k)) :
    |(representationCount (swappedHoles k {2}) (dilatedCompl (swappedHoles k {2}) v) lam : ℝ)
        - (k : ℝ) / 2| ≤ (k : ℝ) / 2 - 1 := by
  rcases special_representationCount_endpoint hk v hv lam with ⟨h1, h2⟩
  have h1R : (1 : ℝ) ≤
      (representationCount (swappedHoles k {2}) (dilatedCompl (swappedHoles k {2}) v) lam : ℝ) := by
    exact_mod_cast h1
  have h2R :
      (representationCount (swappedHoles k {2}) (dilatedCompl (swappedHoles k {2}) v) lam : ℝ)
        ≤ (k : ℝ) - 1 := by
    have hk1 : 1 ≤ k := by omega
    have := (Nat.cast_le (α := ℝ)).mpr h2
    rw [Nat.cast_sub hk1] at this
    simpa using this
  rw [abs_le]
  constructor <;> linarith

end PuncturedIntervalSumsets


/-!
# Chapter 23. Sharpness of the endpoint representation bounds

*Source module: `PuncturedIntervalEndpointSharp.lean`.*

For `k ≥ 8` and `A = A_{2}`, `r_{A+comp A}(k+2) = 1` and
`r_{A+comp A}(2) = k-1`.  The unique representation of `k+2` is
`1 + (k+1)`; the representations of `2` are `0+2`, `(k+2)+k`, and the
`k-3` pairs `a + (2k+2-a)` with `3 ≤ a ≤ k-1`.  Both endpoints of the
endpoint theorem are therefore attained exactly.
-/


set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

open Finset

namespace PuncturedIntervalSumsets

variable {k : ℕ} [NeZero (2 * k)]

lemma eq_natCast_of_val_eq_special {x : ZMod (2 * k)} {c : ℕ}
    (h : x.val = c) : x = (c : ZMod (2 * k)) := by
  rw [← ZMod.natCast_zmod_val x, h]

lemma mem_special_swappedHoles_iff (hk : 8 ≤ k) (x : ZMod (2 * k)) :
    x ∈ swappedHoles k {2} ↔
      x.val = 0 ∨ x.val = 1 ∨ (3 ≤ x.val ∧ x.val ≤ k - 1) ∨ x.val = k + 2 := by
  have hH : ({2} : Finset ℕ) ⊆ range k := by
    intro y hy
    simp only [mem_singleton] at hy
    subst y
    exact mem_range.mpr (by omega)
  rw [repair_mem_swappedHoles hH]
  simp only [mem_singleton]
  have hx := ZMod.val_lt x
  omega

lemma mem_special_compl_iff (hk : 8 ≤ k) (x : ZMod (2 * k)) :
    x ∈ (swappedHoles k {2})ᶜ ↔
      x.val = 2 ∨ x.val = k ∨ x.val = k + 1 ∨
        (k + 3 ≤ x.val ∧ x.val < 2 * k) := by
  rw [mem_compl, mem_special_swappedHoles_iff hk]
  have hx := ZMod.val_lt x
  omega

lemma dilatedCompl_special_one (_hk : 8 ≤ k) :
    dilatedCompl (swappedHoles k {2}) (1 : (ZMod (2 * k))ˣ) =
      (swappedHoles k {2})ᶜ := by
  classical
  ext x
  simp [dilatedCompl]

/-! **Sharpness at `k+2`.**  The only pair `(a,b)` with `a ∈ A`,
`b ∈ comp A` and `a + b = k+2` is `(1, k+1)`.  The membership descriptions
of `A` and `comp A` reduce the verification to a finite case split. -/

/-- The lower endpoint is attained at `λ = k + 2`, by the unique representation
`k + 2 = 1 + (k + 1)`. -/
theorem representationCount_special_one_add (hk : 8 ≤ k) :
    representationCount (swappedHoles k {2})
      (dilatedCompl (swappedHoles k {2}) (1 : (ZMod (2 * k))ˣ))
      ((k + 2 : ℕ) : ZMod (2 * k)) = 1 := by
  classical
  letI : Fact (1 < 2 * k) := ⟨by omega⟩
  rw [dilatedCompl_special_one hk]
  let A : Finset (ZMod (2 * k)) := swappedHoles k {2}
  have hset : ((A ×ˢ Aᶜ).filter fun p =>
      p.1 + p.2 = ((k + 2 : ℕ) : ZMod (2 * k))) =
      ({((1 : ZMod (2 * k)), ((k + 1 : ℕ) : ZMod (2 * k)))} :
        Finset (ZMod (2 * k) × ZMod (2 * k))) := by
    ext p
    rcases p with ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      have ha' := (mem_special_swappedHoles_iff hk a).mp ha
      have hb' := (mem_special_compl_iff hk b).mp hb
      have hba : b = ((k + 2 : ℕ) : ZMod (2 * k)) - a := by
        rw [← hab]
        abel
      have hale : a.val ≤ k + 2 := by omega
      have hbval : b.val = k + 2 - a.val := by
        rw [hba]
        exact val_natCast_sub_of_le (k := k) (c := k + 2) (by omega) hale
      have ha0 : a.val = 1 := by
        by_contra hne
        have hbaA : b ∈ A := by
          apply (mem_special_swappedHoles_iff hk b).mpr
          omega
        exact (mem_compl.mp hb) hbaA
      constructor
      · simpa using eq_natCast_of_val_eq_special ha0
      · apply eq_natCast_of_val_eq_special
        omega
    · rintro ⟨rfl, rfl⟩
      have h1A : (1 : ZMod (2 * k)) ∈ A := by
        apply (mem_special_swappedHoles_iff hk _).mpr
        rw [ZMod.val_one]
        omega
      have hk1c : ((k + 1 : ℕ) : ZMod (2 * k)) ∈ Aᶜ := by
        apply (mem_special_compl_iff hk _).mpr
        rw [ZMod.val_natCast_of_lt (by omega : k + 1 < 2 * k)]
        omega
      refine ⟨⟨h1A, hk1c⟩, ?_⟩
      push_cast
      ring
  change ((A ×ˢ Aᶜ).filter fun p =>
    p.1 + p.2 = ((k + 2 : ℕ) : ZMod (2 * k))).card = 1
  rw [hset]
  simp

/-- The `k-1` representations at `λ = 2`, indexed by `i < k-1`. -/
def endpointTwoPair (k i : ℕ) : ZMod (2 * k) × ZMod (2 * k) :=
  if i = 0 then (0, 2)
  else if i = k - 2 then
    (((k + 2 : ℕ) : ZMod (2 * k)), ((k : ℕ) : ZMod (2 * k)))
  else
    (((i + 2 : ℕ) : ZMod (2 * k)), ((2 * k - i : ℕ) : ZMod (2 * k)))

lemma endpointTwoPair_fst_val (hk : 8 ≤ k) {i : ℕ} (hi : i < k - 1) :
    (endpointTwoPair k i).1.val =
      if i = 0 then 0 else if i = k - 2 then k + 2 else i + 2 := by
  unfold endpointTwoPair
  split_ifs with hi0 hik
  · simp
  · exact ZMod.val_natCast_of_lt (by omega)
  · exact ZMod.val_natCast_of_lt (by omega)

@[simp] lemma endpointTwoPair_zero (k : ℕ) :
    endpointTwoPair k 0 = (0, 2) := by
  simp [endpointTwoPair]

lemma endpointTwoPair_eq_last {k : ℕ} (hk : k - 2 ≠ 0) :
    endpointTwoPair k (k - 2) =
      (((k + 2 : ℕ) : ZMod (2 * k)), ((k : ℕ) : ZMod (2 * k))) := by
  simp [endpointTwoPair, hk]

lemma endpointTwoPair_eq_middle {k i : ℕ} (hi0 : i ≠ 0) (hik : i ≠ k - 2) :
    endpointTwoPair k i =
      (((i + 2 : ℕ) : ZMod (2 * k)), ((2 * k - i : ℕ) : ZMod (2 * k))) := by
  simp [endpointTwoPair, hi0, hik]

lemma natCast_two_mul_add_special (k c : ℕ) :
    ((2 * k + c : ℕ) : ZMod (2 * k)) = (c : ZMod (2 * k)) := by
  rw [show 2 * k + c = c + 2 * k by omega, Nat.cast_add, ZMod.natCast_self, add_zero]

lemma endpointTwoPair_mem (hk : 8 ≤ k) {i : ℕ} (hi : i < k - 1) :
    endpointTwoPair k i ∈
      ((swappedHoles k {2}) ×ˢ (swappedHoles k {2})ᶜ).filter
        (fun p => p.1 + p.2 = (2 : ZMod (2 * k))) := by
  have hk2 : 2 < 2 * k := by omega
  unfold endpointTwoPair
  split_ifs with hi0 hik
  · subst i
    simp only [mem_filter, mem_product]
    have h0A : (0 : ZMod (2 * k)) ∈ swappedHoles k {2} := by
      apply (mem_special_swappedHoles_iff hk _).mpr
      simp
    have h2c : (2 : ZMod (2 * k)) ∈ (swappedHoles k {2})ᶜ := by
      apply (mem_special_compl_iff hk _).mpr
      left
      exact ZMod.val_natCast_of_lt hk2
    refine ⟨⟨h0A, h2c⟩, ?_⟩
    simp
  · simp only [mem_filter, mem_product]
    have haA : ((k + 2 : ℕ) : ZMod (2 * k)) ∈ swappedHoles k {2} := by
      apply (mem_special_swappedHoles_iff hk _).mpr
      rw [ZMod.val_natCast_of_lt (by omega : k + 2 < 2 * k)]
      omega
    have hbC : ((k : ℕ) : ZMod (2 * k)) ∈ (swappedHoles k {2})ᶜ := by
      apply (mem_special_compl_iff hk _).mpr
      rw [ZMod.val_natCast_of_lt (by omega : k < 2 * k)]
      omega
    refine ⟨⟨haA, hbC⟩, ?_⟩
    rw [show (2 : ZMod (2 * k)) = ((2 : ℕ) : ZMod (2 * k)) by norm_num,
      ← natCast_two_mul_add_special k 2]
    rw [← Nat.cast_add]
    congr 1
    omega
  · simp only [mem_filter, mem_product]
    have hi0' : 1 ≤ i := by omega
    have hik' : i ≤ k - 3 := by omega
    have haA : ((i + 2 : ℕ) : ZMod (2 * k)) ∈ swappedHoles k {2} := by
      apply (mem_special_swappedHoles_iff hk _).mpr
      rw [ZMod.val_natCast_of_lt (by omega : i + 2 < 2 * k)]
      omega
    have hbC : ((2 * k - i : ℕ) : ZMod (2 * k)) ∈ (swappedHoles k {2})ᶜ := by
      apply (mem_special_compl_iff hk _).mpr
      rw [ZMod.val_natCast_of_lt (by omega : 2 * k - i < 2 * k)]
      omega
    refine ⟨⟨haA, hbC⟩, ?_⟩
    rw [show (2 : ZMod (2 * k)) = ((2 : ℕ) : ZMod (2 * k)) by norm_num,
      ← natCast_two_mul_add_special k 2]
    rw [← Nat.cast_add]
    congr 1
    omega

lemma endpointTwoPair_injOn (hk : 8 ≤ k) :
    Set.InjOn (endpointTwoPair k) (range (k - 1)) := by
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  have hv := congrArg (fun p : ZMod (2 * k) × ZMod (2 * k) => p.1.val) hij
  rw [endpointTwoPair_fst_val hk hi, endpointTwoPair_fst_val hk hj] at hv
  split_ifs at hv with hi0 hik hj0 hjk <;> omega

/-! **Sharpness at `2`.**  The representations are `0+2`, `(k+2)+k`, and
the `k-3` pairs `a + (2k+2-a)` with `3 ≤ a ≤ k-1`; the injection is checked
using the `k ≥ 8` bounds. -/

/-- The upper endpoint is attained at `λ = 2`: there are exactly `k - 1`
representations, namely `0 + 2`, the middle family, and `(k + 2) + k`. -/
theorem representationCount_special_one_two (hk : 8 ≤ k) :
    representationCount (swappedHoles k {2})
      (dilatedCompl (swappedHoles k {2}) (1 : (ZMod (2 * k))ˣ))
      (2 : ZMod (2 * k)) = k - 1 := by
  classical
  rw [dilatedCompl_special_one hk]
  let A : Finset (ZMod (2 * k)) := swappedHoles k {2}
  have hset : ((A ×ˢ Aᶜ).filter fun p => p.1 + p.2 = (2 : ZMod (2 * k))) =
      (range (k - 1)).image (endpointTwoPair k) := by
    ext p
    rcases p with ⟨a, b⟩
    simp only [mem_filter, mem_product]
    constructor
    · intro hp
      rcases hp with ⟨⟨ha, hb⟩, hab⟩
      have ha' := (mem_special_swappedHoles_iff hk a).mp ha
      have hb' := (mem_special_compl_iff hk b).mp hb
      have hba : b = (2 : ZMod (2 * k)) - a := by
        rw [← hab]
        abel
      by_cases hale : a.val ≤ 2
      · have hbval : b.val = 2 - a.val := by
          rw [hba]
          exact val_natCast_sub_of_le (k := k) (c := 2) (by omega) hale
        have ha0 : a.val = 0 := by omega
        apply mem_image.mpr
        refine ⟨0, mem_range.mpr (by omega), ?_⟩
        rw [endpointTwoPair_zero]
        symm
        apply Prod.ext
        · change a = (0 : ZMod (2 * k))
          simpa using eq_natCast_of_val_eq_special ha0
        · change b = (2 : ZMod (2 * k))
          have hb2 : b.val = 2 := by omega
          simpa using eq_natCast_of_val_eq_special hb2
      · have hbval : b.val = 2 + (2 * k - a.val) := by
          rw [hba]
          exact val_natCast_sub_of_lt (k := k) (c := 2) (by omega) (by omega)
        rcases ha' with ha0 | ha1 | hamid | halast
        · omega
        · omega
        · have hi : a.val - 2 < k - 1 := by omega
          have hi0 : a.val - 2 ≠ 0 := by omega
          have hik : a.val - 2 ≠ k - 2 := by omega
          apply mem_image.mpr
          refine ⟨a.val - 2, mem_range.mpr hi, ?_⟩
          rw [endpointTwoPair_eq_middle hi0 hik]
          symm
          apply Prod.ext
          · change a = ((a.val - 2 + 2 : ℕ) : ZMod (2 * k))
            rw [show a.val - 2 + 2 = a.val by omega]
            exact (ZMod.natCast_zmod_val a).symm
          · change b = ((2 * k - (a.val - 2) : ℕ) : ZMod (2 * k))
            apply eq_natCast_of_val_eq_special
            omega
        · have hi : k - 2 < k - 1 := by omega
          apply mem_image.mpr
          refine ⟨k - 2, mem_range.mpr hi, ?_⟩
          rw [endpointTwoPair_eq_last (by omega : k - 2 ≠ 0)]
          symm
          apply Prod.ext
          · change a = ((k + 2 : ℕ) : ZMod (2 * k))
            exact eq_natCast_of_val_eq_special halast
          · change b = ((k : ℕ) : ZMod (2 * k))
            apply eq_natCast_of_val_eq_special
            omega
    · intro hp
      rcases mem_image.mp hp with ⟨i, hi, hiEq⟩
      have hmem := endpointTwoPair_mem hk (mem_range.mp hi)
      rw [hiEq] at hmem
      simpa only [mem_filter, mem_product] using hmem
  change ((A ×ˢ Aᶜ).filter fun p => p.1 + p.2 = (2 : ZMod (2 * k))).card = k - 1
  calc
    _ = ((range (k - 1)).image (endpointTwoPair k)).card := congrArg card hset
    _ = (range (k - 1)).card := card_image_of_injOn (endpointTwoPair_injOn hk)
    _ = k - 1 := card_range _

end PuncturedIntervalSumsets
