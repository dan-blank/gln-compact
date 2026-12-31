import ZilberPink.Siegel.HeightBound.Classes.GeneratorValues
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym Tot Fib IsCov UpperHalfPlaneSet₃ actF actV)
open SiegelZilberPink.ScaleAuxiliaryFunction (AZ IntegralClosureRat K0 val intPolyEval Model Sep Sat HasPolyHouseBound PS)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : Gen g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def PlaceOfEmbedding₇ (O : ValuationSubring L) (ι : G.K T ξ →ₐ[K0 T] L) : ValuationSubring (G.K T ξ) := O.comap (ι : G.K T ξ →+* L)

theorem place_L₂ (hP : PlaceConditionsTransport) (I : Idx g M m) (O : ValuationSubring L) (σ : L ≃ₐ[K0 T] L) (l : ℕ) (v v' : MatrixTensorSquare₂ g ℤ)
    (t : ThetaNullType g M) : ((PlaceOfEmbedding₇ G T ξ O (res _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (σ (ξ I.z)) < 1) ∧
    (ExistsLevelRelation (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (PlaceOfEmbedding₇ G T ξ O (res _ σ)) ↔ ExistsLevelRelation (ξ I.ζ) G.U G.U' (pl O σ)) ∧
    (PP l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (PlaceOfEmbedding₇ G T ξ O (res _ σ)) t ↔
      PP l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (pl O σ) t) :=
  ⟨(hP g M _ _ (res (G.K T ξ) σ : G.K T ξ →+* L) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).1,
    (hP g M _ _ (algebraMap (G.K T ξ) L) (pl O σ) l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).2⟩

theorem place_C (hP : PlaceConditionsTransport) (I : Idx g M m) (O : ValuationSubring ℂ) {σ : L ≃ₐ[K0 T] L} {l : ℕ} {c₀ : LevelCharacteristic g M}
    {p : TT g n m} (h : ModelPointLiesUnder G c₀ l T ξ (fun a => G.j (σ a)) p) (v v' : MatrixTensorSquare₂ g ℤ) (t : ThetaNullType g M) :
    ((PlaceOfEmbedding₇ G T ξ (O.comap G.j) (res _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (p.2.2 I.z) < 1) ∧
    (ExistsLevelRelation (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (PlaceOfEmbedding₇ G T ξ (O.comap G.j) (res _ σ)) ↔
      ExistsLevelRelation (p.2.2 I.ζ) (un l c₀ (t1 p.2)) (un l c₀ (t2 p.2)) O) ∧
    (PP l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (PlaceOfEmbedding₇ G T ξ (O.comap G.j) (res _ σ)) t ↔
      PP l v v' (p.2.2 I.ζ) (p.2.2 I.z) (un l c₀ (t1 p.2)) (un l c₀ (t2 p.2)) O t) := by
  have e1 : un l c₀ (t1 p.2) = fun a => G.j (σ (G.U a)) := funext fun a => (h.2.2.2 a).1.symm
  have e2 : un l c₀ (t2 p.2) = fun a => G.j (σ (G.U' a)) := funext fun a => (h.2.2.2 a).2.symm
  rw [e1, e2, h.2.1 I.z, h.2.1 I.ζ]
  exact hP g M _ _ (G.j.comp (res (G.K T ξ) σ : G.K T ξ →+* L)) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ)
    (G.b T ξ) t
end

theorem exists_fin {α : Type} [Finite α] (P : α → Prop) : ∃ B : Finset α, ∀ a, a ∈ B ↔ P a :=
  ⟨(Set.toFinite {a | P a}).toFinset, fun _ => Set.Finite.mem_toFinset _⟩

end SiegelZilberPink.SiegelHeightBound
