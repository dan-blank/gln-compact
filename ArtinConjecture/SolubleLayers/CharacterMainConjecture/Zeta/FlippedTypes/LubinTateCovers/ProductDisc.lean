import ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsProduct
noncomputable section
namespace ArtinSoluble.C.Rec.FamProd
open Filter Topology Function Disc

variable {p : ℕ} [Fact p.Prime] {ι d : Type} {δ Y V : ι → Type}

def disc (E : ∀ i, Disc p (δ i) (Y i)) (ε : d ≃ Σ i, δ i) : Disc p d (∀ i, Y i) where
  T x a := (E (ε a).1).T (x _) (ε a).2
  inj x y h := funext fun i => (E i).inj (funext fun k => (ε.surjective.forall (p := fun s => (E s.1).T (x _) s.2 = (E s.1).T (y _) s.2)).mpr (congrFun h) ⟨i, k⟩)
  lt _ _ := (E _).lt _ _
  surj t h := by
    choose x e using fun i => (E i).surj (fun k => t (ε.symm ⟨i, k⟩)) fun _ => h _
    exact ⟨x, by simp [e]⟩

variable [Fintype ι] [Fintype d] [DecidableEq d] [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] [∀ i, TopologicalSpace (V i)]
  {E : ∀ i, Disc p (δ i) (Y i)} (ε : d ≃ Σ i, δ i) {f : ∀ i, δ i → Y i → ℂ_[p]} {v : ∀ i, V i → Y i} {Ψ : ∀ i, V i → ℂ_[p]} {u w : ∀ i, Y i → ℂ_[p]}

end ArtinSoluble.C.Rec.FamProd
