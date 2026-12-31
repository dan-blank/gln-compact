import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.GaloisNumbers
noncomputable section
namespace ArtinSoluble.G.Base
open Iwasawa IsLocalRing

variable (p : ℕ) [Fact p.Prime] {A A' B B' G H ι : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing B'] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H] {U : OpenSubgroup H}

section
variable (f : A →+* B) (n : H ⧸ U.toSubgroup →* B)

def evalAt : Iwasawa A H →+* B := (MonoidAlgebra.liftNCRingHom f n fun _ _ => .all _ _).comp (proj U).toRingHom

@[simp] theorem evalAt_alg (a : A) : evalAt f n (algebraMap _ _ a) = f a := by simp [evalAt]
@[simp] theorem evalAt_of (h : H) : evalAt f n (of _ h) = n h := by simp [evalAt]

end

variable [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] [PComplete p A'] (γ : G →ₜ* H)

variable (A) in
def comul : Iwasawa A G →+* Iwasawa (Iwasawa A G) H := ((prodEquiv (p := p) A G H).toAlgHom.comp (push A ((ContinuousMonoidHom.id G).prod γ))).toRingHom

@[simp] theorem comul_alg (a : A) : comul p A γ (algebraMap _ _ a) = algebraMap (Iwasawa A G) _ (algebraMap _ _ a) := AlgHom.commutes _ _
@[simp] theorem comul_of (g : G) : comul p A γ (of _ g) = algebraMap _ _ (of A g) * of _ (γ g) := by simp [comul]

instance [IsLocalRing A] : IsLocalHom (comul p A γ) :=
  ⟨fun x h => (isLocalHom_push (p := p) _).1 x ((isUnit_map_iff (prodEquiv (p := p) A G H) _).mp h)⟩

variable (f : Iwasawa A G →+* B) (n : H ⧸ U.toSubgroup →* B)

def twPt : Iwasawa A G →+* B := (evalAt f n).comp (comul p A γ)

@[simp] theorem twPt_alg (a : A) : twPt p γ f n (algebraMap _ _ a) = f (algebraMap _ _ a) := by simp [twPt]
@[simp] theorem twPt_of (g : G) : twPt p γ f n (of _ g) = f (of _ g) * n (γ g) := by simp [twPt]

variable {p}

end ArtinSoluble.G.Base
