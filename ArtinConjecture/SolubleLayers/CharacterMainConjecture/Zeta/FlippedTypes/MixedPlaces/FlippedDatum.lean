import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Cochains
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardTypes
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FlipDefs
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.HahnBanachIngleton
import ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.Weil
import ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.Tilt
namespace ArtinSoluble.C.Zeta.Flip.MixedPlaces
open Z NumberField
open Z.K (CMTypeData Induces FlipDat)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {star : Bool} {k : IntermediateField ℚ Qb} [NumberField k] {g h : GQ}

theorem conj_emb : ComplexEmbedding.conjugate (Zeta.emb k g) = Zeta.emb k (Qb.conj * g) := Std.conjugate_embOf

theorem induces {w} : Induces B.ι (Zeta.emb k g) w ↔ pl k (B.inducedPlace g) = w := by
  rw [eq_comm, IsDedekindDomain.HeightOneSpectrum.ext_iff, SetLike.ext_iff]
  exact forall_congr' fun x => iff_congr .rfl ((norm_emb_lt_one k g _).trans ((pl k _).valuation_lt_one_iff_mem x))

variable (B) in
structure Rep (X : CMTypeData k p) (Φ : Set GQ) : Prop where
  ι : X.ι = B.ι
  mem : ∀ g, Zeta.emb k g ∈ X.Φ ↔ g ∈ Φ

variable {X : CMTypeData k p} {Φ : Set GQ}

theorem Rep.ex (r : Rep B X Φ) (Q : Prop → Prop) (w) :
    (∃ σ, Q (σ ∈ X.Φ) ∧ Induces X.ι σ w) ↔ ∃ g, Q (g ∈ Φ) ∧ pl k (B.inducedPlace g) = w := by
  rw [(emb_onto k).exists]; simp only [r.ι, r.mem, induces]

variable (t star) in
structure Dat {D : P.Boundary p ℂ_[p]} {f : ℕ} (T : FlipDat X D f) : Prop where
  two : 2 ≤ f
  c : T.c = .id _
  rep : Rep B X (B.type star)
  rep' : ∀ cs, Rep B (T.cm cs 0) t.Φ
  Ω : ∀ cs g m, (T.cm cs 0).Ω ⟨Zeta.emb k g, m⟩ = t.Ω g
  mixed : ∀ g, B.inducedPlace g ∈ t.mixed ↔ ∃ u r, Zeta.emb k g = T.τ u r
  ord : ∀ g, B.inducedPlace g ∉ t.mixed → (g ∈ t.Φ ↔ g ∈ B.type star)
  po : ∃ g ∈ B.type star, B.inducedPlace g ∉ t.mixed
  et : ∃ g ∉ B.type star, B.inducedPlace g ∉ t.mixed

end ArtinSoluble.C.Zeta.Flip.MixedPlaces
