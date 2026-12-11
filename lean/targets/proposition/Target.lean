import Mathlib

open scoped BigOperators

abbrev QutritCalibration.Vector := Fin 3 → ℂ
abbrev QutritCalibration.RealMatrix := Matrix (Fin 3) (Fin 3) ℝ
abbrev QutritCalibration.ComplexMatrix := Matrix (Fin 3) (Fin 3) ℂ

def QutritCalibration.IsProbe (ψ : QutritCalibration.Vector) : Prop :=
  (∑ j : Fin 3, star (ψ j) * ψ j) = 1 ∧
  (∑ j : Fin 3, ψ j * ψ j) = 0

noncomputable def QutritCalibration.probe (sign : ℝ) : QutritCalibration.Vector :=
  fun j =>
    if j = 0 then Complex.I / 2
    else if j = 1 then 1 / Complex.ofReal (Real.sqrt 2)
    else Complex.ofReal sign * Complex.I / 2

def QutritCalibration.TracePreserving {r : ℕ}
    (K : Fin r → QutritCalibration.RealMatrix) : Prop :=
  (∑ a : Fin r, (K a).transpose * K a) = 1

noncomputable def QutritCalibration.krausVector (A : QutritCalibration.RealMatrix)
    (ψ : QutritCalibration.Vector) : QutritCalibration.Vector :=
  fun j => ∑ k : Fin 3, Complex.ofReal (A j k) * ψ k

/-- Vanishing of all bilinear Kraus overlaps expresses orthogonality to the conjugate support. -/
def QutritCalibration.Freezes {r : ℕ} (K : Fin r → QutritCalibration.RealMatrix)
    (ψ : QutritCalibration.Vector) : Prop :=
  ∀ a b : Fin r,
    (∑ j : Fin 3,
      QutritCalibration.krausVector (K a) ψ j *
      QutritCalibration.krausVector (K b) ψ j) = 0

noncomputable def QutritCalibration.conjugateBy (A : QutritCalibration.RealMatrix)
    (X : QutritCalibration.ComplexMatrix) : QutritCalibration.ComplexMatrix :=
  (A.map Complex.ofReal) * X * (A.transpose.map Complex.ofReal)

def QutritCalibration.IsOrthogonalConjugation {r : ℕ}
    (K : Fin r → QutritCalibration.RealMatrix) : Prop :=
  ∃ U : QutritCalibration.RealMatrix, U.transpose * U = 1 ∧
    ∀ X : QutritCalibration.ComplexMatrix,
      (∑ a : Fin r, QutritCalibration.conjugateBy (K a) X) =
        QutritCalibration.conjugateBy U X

open QutritCalibration in
def wishpool_target_prop : Prop :=
  IsProbe (probe 1) ∧ IsProbe (probe (-1)) ∧
  (∀ (r : ℕ) (K : Fin r → QutritCalibration.RealMatrix),
    TracePreserving K → Freezes K (probe 1) → Freezes K (probe (-1)) →
    (∀ ψ : QutritCalibration.Vector, IsProbe ψ → Freezes K ψ) ∧
      IsOrthogonalConjugation K) ∧
  (∀ ψ : QutritCalibration.Vector, IsProbe ψ →
    ∃ K : Fin 2 → QutritCalibration.RealMatrix, TracePreserving K ∧ Freezes K ψ ∧
      ∃ χ : QutritCalibration.Vector, IsProbe χ ∧ ¬ Freezes K χ)
