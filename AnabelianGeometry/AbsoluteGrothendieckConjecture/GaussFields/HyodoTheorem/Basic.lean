import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Statement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {CC : Type*} [NontriviallyNormedField CC] {K : Subfield CC}

theorem isometricAutFixing_mul_apply (σ τ : isometricAutFixing K) (a : CC) : (σ * τ).1 a = σ.1 (τ.1 a) := rfl

theorem isometricAutFixing_norm (σ : isometricAutFixing K) (a : CC) : ‖σ.1 a‖ = ‖a‖ := σ.2.1 a

theorem isometricAutFixing_fix (σ : isometricAutFixing K) {a : CC} (ha : a ∈ K) : σ.1 a = a := σ.2.2 a ha

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
