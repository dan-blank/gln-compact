import Reciprocity.FontaineMazur.Local.Parameters.AtEll.Examples
import Reciprocity.FontaineMazur.Local.Parameters.AtEll.PeriodSpace
import Reciprocity.FontaineMazur.Local.Parameters.AtEll.Purity
import Reciprocity.FontaineMazur.Local.Parameters.AtEll.Transport
import Reciprocity.FontaineMazur.Local.Parameters.WeilDeligne.Main
import Reciprocity.FontaineMazur.Local.Parameters.TraceHypotheses

noncomputable section

open Matrix FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Parameters

open AtEll

variable {ℓ r w : ℕ} [Fact ℓ.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {p : Nat.Primes}
  {ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)}

local notation "𝕜" => PadicAlgCl ℓ

variable [IsAlgClosed Ω] [Inputs.EllipticCurves]

def AtEll.Embedding.functor {𝔓 : PrimeAbove Ω p} (E : Embedding ℓ 𝔓) (σ : 𝕜 →+* ℂ) : LocalFunctor σ 𝔓 where
  domain := characters ℓ Ω
  trace τ j φ := localTrace E.e j (E.lift φ) τ
  add a b m := ⟨mem_of_isSummand m ⟨a, by rwa [add_sub_cancel_left]⟩, fun _ _ _ _ => map_add ..⟩
  mul a b := (localTrace_mul E.e a b).imp_right fun h _ _ _ deg => h _ _ (E.isWeil deg)
  permutation H isOpen := (localTrace_fixedCount E.e isOpen).imp_right fun h _ _ _ deg => by rw [h _ _ (E.isWeil deg), E.restrict_lift]
  tate := by
    obtain ⟨ρ, c, curve, kummer, form⟩ := Periods.exists_split_tateCurve ℓ E.e
    rw [E.eq]
    exact ⟨ρ, curve, (localTrace_kummer E.e curve.continuous kummer form).imp_right fun h _ _ _ deg => h _ _ (E.isWeil deg)⟩
  transport ar irr m := by
    obtain ⟨r, ρ, a, span, rfl⟩ := exists_isAdmissible m ar.isTrace.isSummand irr
    obtain ⟨F⟩ := a.nonempty_frame E.e
    obtain ⟨B⟩ := F.nonempty_basis
    exact ⟨r, B.weilDeligne E, B.isTransported E σ a span ar,
      fun _ _ _ deg => (a.localTrace_eq F (E.isWeil deg)).trans (B.trace_mat F (E.isWeil deg)).symm⟩

end FontaineMazurTheory.Local.Parameters
