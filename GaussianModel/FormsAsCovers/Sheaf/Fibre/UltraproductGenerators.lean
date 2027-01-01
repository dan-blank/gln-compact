import GaussianModel.FormsAsCovers.Sheaf.Fibre.Generators

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf.Fibre

open CategoryTheory Limits RamanujanBound Filter Topology
open NullSerreQuotient (Q)

variable {I S : Type*} (𝒰 : Ultrafilter I) {K K' C : I → Type*} [∀ i, Category (K i)] [∀ i, Abelian (K i)] [∀ i, SemiLength (K i)] [∀ i, Category (K' i)]
  [∀ i, Abelian (K' i)] [∀ i, SemiLength (K' i)] [∀ i, Category (C i)] [∀ i, Abelian (C i)] [∀ i, SemiLength (C i)] (J : ∀ i, K i ⥤ C i) [∀ i, Scales (J i) 1]

abbrev famMap : BddFamily 𝒰 K ⥤ BddFamily 𝒰 C :=
  BddFamily.lift 𝒰 (fun i => BddFamily.eval 𝒰 K i ⋙ J i) fun X => X.2.imp fun _ h => h.mono fun i => ((len_obj (J i) _).trans (one_mul _)).trans_le

instance [∀ i, (J i).Additive] : (famMap 𝒰 J).Additive := ⟨BddFamily.hom_ext fun i => (J i).map_add⟩

variable {J} {E : ∀ i, K' i ⥤ C i} [∀ i, Scales (E i) 1] {act : ∀ i, S → (E i ⟶ E i)} {y : S} (is : ∀ i A, Gen (J i) ((E i).obj A) → Prop) {ε : I → ℝ}

variable {𝒰 is}

end FormsAsCovers.Sheaf.Fibre
