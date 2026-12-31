import ArtinConjecture.GaloisFields.Families.HidaControl.CohomologyEmbedding
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

def extendPureTensor {L : Type} [Field L] {n m : ℕ} (m' : ℕ) (e : Fin n) (f : ∀ j, TensorModelFactor L n m j) : ∀ j, TensorModelFactor L n (m + m') j
  | .inl q => if h : q.val < m then (show Fin n → L from f (.inl ⟨q.val, h⟩)) else (show Fin n → L from Pi.single e 1)
  | .inr _ => (show L from f (.inr ()))

def IsBuiltFromBasicWeight {B : Base} {D : Datum B} (W0 : BasicWeightData D) (χ : Arith D) (W : LowestWeightDataChoice D (lamOf χ)) : Prop :=
  ∀ τ : D.F →+* Ql B.p,
    (χ.m τ = 0 → HEq (W τ) W0) ∧
    (0 < χ.m τ → (W τ).m = W0.m + χ.m τ ∧ (W τ).k = W0.k ∧
      ∃ (t : ℕ) (fs : Fin t → ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j),
        W0.v = ∑ i, PiTensorProduct.tprod (Ql B.p) (fs i) ∧
        HEq (W τ).S (Submodule.span (Ql B.p) (Set.range fun g : GL (Fin D.N) (Ql B.p) =>
          tensorPowerDetRep (Ql B.p) D.N (W0.m + χ.m τ) W0.k g
            (∑ i, PiTensorProduct.tprod (Ql B.p) (extendPureTensor (χ.m τ) (lastIndex₂ D) (fs i))))))

end ArtinGalois.Fam
