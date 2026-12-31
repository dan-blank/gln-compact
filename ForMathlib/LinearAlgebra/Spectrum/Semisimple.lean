import ForMathlib.LinearAlgebra.Nilpotent.Basic

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem Module.End.IsSemisimple.of_injective {f : End K V} {g : End K W} {T : V →ₗ[K] W}
    (injective : Function.Injective T) (eq : ∀ v, T (f v) = g (T v)) (hg : g.IsSemisimple) :
    f.IsSemisimple :=
  have : IsSemisimpleModule (Polynomial K) (AEval' g) := hg
  IsSemisimpleModule.of_injective (LinearMap.ofAEval f ((AEval'.of g).toLinearMap ∘ₗ T)
    fun x ↦ by simp [AEval'.X_smul_of, eq]) injective
