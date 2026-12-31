import GaussianModel.MaassForms.TwoLegs.Theta.Rationality

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Galois Filter Topology Line Adelic Descent
open GaussianFoundations.Integers (Cover constants)

variable {ℓ : ℕ} [Fact ℓ.Prime] {τ σ : Scale} {F E : Type} [Field F] [NumberField F] [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E]
  {L k : Lin} [World L] [Tensor k] [Complete k] [IsRich k] {𝒱 : Ultrafilter ℕ} {Q : Quadratic ℓ E} {𝓦 : Wide τ F L} {hat : Point (FieldUltrapower 𝒱 L) k}
  {emb : SitedFieldEmbedding L k} {C : Curve k (Shift ℓ) (Plane ℓ)} {𝒜 : Adic σ E k} {r : σ → ℤ} {c : ℝ} {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}

namespace Theta

theorem exists_scalar (Q : Quadratic ℓ E) {n : ℕ} (h : n ≠ 0) : ∃ t : Q.ideles, t.1.1 = n :=
  have u : IsUnit (n : Matrix (Fin 2) (Fin 2) (𝔸 ℓ)) := by simpa using (Nat.cast_ne_zero.2 h).isUnit.map (algebraMap ℚ (Matrix (Fin 2) (Fin 2) (𝔸 ℓ)))
  ⟨⟨u.unit, Nat.cast_commute n _⟩, rfl⟩

variable [Sheaves L] [Places L] (A : Artin F N ℓ) {ι : Type} [Finite ι] {X : L.Sub ι} {z z' : Z} {u u' : Cl F}

def idelic : SubField L := ⨅ g : {g // (g, 1) ∈ A.rel}, Integers.agree (N.act g) ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤)

variable {A}

theorem mem_idelic : idelic A X ↔ N.field X ∧ ∀ g, (g, 1) ∈ A.rel → N.act g X = X := by
  have : idelic A X ↔ ∀ g, (g, 1) ∈ A.rel → N.field X ∧ N.act g X = X := by simp [idelic]
  exact this.trans ⟨fun h => ⟨(h 1 (one_mem _)).1, fun g m => (h g m).2⟩, fun h g m => ⟨h.1, h.2 g m⟩⟩

theorem act_congr (h : idelic A X) (a : (z, u) ∈ A.rel) (b : (z', u) ∈ A.rel) : N.act z X = N.act z' X := by
  obtain ⟨m, f⟩ := mem_idelic.1 h
  rw [← inv_mul_cancel_right z z', ← N.act.apply_apply _ _ m, f _ (by simpa using mul_mem a (inv_mem b))]

theorem idelic_act (h : idelic A X) (a : (z, u) ∈ A.rel) : idelic A (N.act z X) := mem_idelic.2 ⟨N.act.mem _ (mem_idelic.1 h).1, fun g m =>
  (N.act.apply_apply _ _ (mem_idelic.1 h).1).trans (act_congr h (by simpa using mul_mem a m) a)⟩

def act (a : (z, u) ∈ A.rel) : SitedFieldEmbedding (idelic A).lin (idelic A).lin :=
  ((idelic A).toLin.comp ((N.act z).restrict (show idelic A ≤ _ from fun _ _ _ h => (mem_idelic.1 h).1)) fun _ _ _ h => idelic_act h a).toSitedFieldEmbedding

theorem incl_act (a : (z, u) ∈ A.rel) (X : (idelic A).lin.Sub ι) : (idelic A).incl (act a X) = N.act z ((idelic A).incl X) :=
  (idelic A).incl_retract (idelic_act ((idelic A).incl_mem X) a)

theorem act_comm (h : idelic A X) (a : (z, u) ∈ A.rel) (b : (z', u') ∈ A.rel) : N.act (z * z') X = N.act (z' * z) X :=
  act_congr (u := u * u') h (mul_mem a b) (by rw [mul_comm u]; exact mul_mem b a)

variable [ExactLines] [Boxes] [TwoLines] [Reciprocity] [Integers.Large L]

end Theta
end Maass.Legs
