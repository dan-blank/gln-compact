import Results.Clauses.GaloisRepresentations.IsobaricSums.Defs
import Reciprocity.FontaineMazur.EllipticCurves.TateModule
import Reciprocity.FontaineMazur.EllipticCurves.SatoTate.Statement
import ForMathlib.Modular.Galois.TorsionRepresentation
import Reciprocity.FontaineMazur.Local.Periods.TateCurve.Basis

set_option autoImplicit false

noncomputable section

open Matrix Map

namespace MainClauses.ArithmeticGeometry.Elliptic

open FontaineMazurTheory.Elliptic

theorem limit_change {R A : Type} [CommRing R] [AddCommGroup A] {N : ℕ} [NeZero N] (π : R →+* ZMod N)
    (b : (Fin 2 → R) →+ A) (hb : ∀ v w, b v = b w ↔ ∀ i, π (v i) = π (w i))
    (e : (Fin 2 → ZMod N) →+ A) (inj : Function.Injective e) (mem : ∀ v, b v ∈ e.range) :
    ∃ P : GL (Fin 2) (ZMod N), ∀ v, b v = e (P.val *ᵥ fun i => π (v i)) := by
  choose s hs using ZMod.ringHom_surjective π
  choose c hc using fun x : Fin 2 → ZMod N => AddMonoidHom.mem_range.1 (mem fun i => s (x i))
  have add : ∀ x y, c (x + y) = c x + c y := fun x y => inj (by
    rw [map_add, hc, hc, hc, ← map_add, hb]
    intro i
    simp [hs])
  let c' : (Fin 2 → ZMod N) →ₗ[ZMod N] (Fin 2 → ZMod N) := (AddMonoidHom.mk' c add).toZModLinearMap N
  have hP : ∀ x, LinearMap.toMatrix' c' *ᵥ x = c x := fun x => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  have cinj : Function.Injective c := fun x y h => by
    have h' := congrArg e h
    rw [hc, hc, hb] at h'
    funext i
    simpa [hs] using h' i
  have unit : IsUnit (LinearMap.toMatrix' c') := by
    rw [← Matrix.mulVec_surjective_iff_isUnit]
    intro y
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective cinj y
    exact ⟨x, (hP x).trans hx⟩
  obtain ⟨P, hP'⟩ := unit
  refine ⟨P, fun v => ?_⟩
  rw [hP', hP, hc, hb]
  intro i
  rw [hs]

theorem limit_map_trace {R S : Type} [CommRing R] [CommRing S] (π : R →+* S) (Y : Matrix (Fin 2) (Fin 2) R) :
    π Y.trace = (π.mapMatrix Y).trace := by
  simp [Matrix.trace_fin_two]

end MainClauses.ArithmeticGeometry.Elliptic
