${
  $d t z k j w u $.
  $d t A $.
  $d t F $.
  $d t P $.
  $d t T $.
  $d t X $.
  $d t Y $.
  $d t R $.
  $d t D $.
  $d z A $.
  $d z F $.
  $d z P $.
  $d z T $.
  $d z X $.
  $d z Y $.
  $d z R $.
  $d z D $.
  $d k A $.
  $d k F $.
  $d k P $.
  $d k T $.
  $d k X $.
  $d k Y $.
  $d k R $.
  $d k D $.
  $d j A $.
  $d j F $.
  $d j P $.
  $d j T $.
  $d j X $.
  $d j Y $.
  $d j R $.
  $d j D $.
  $d w A $.
  $d w F $.
  $d w P $.
  $d w T $.
  $d w X $.
  $d w Y $.
  $d w R $.
  $d w D $.
  $d u A $.
  $d u F $.
  $d u P $.
  $d u T $.
  $d u X $.
  $d u Y $.
  $d u R $.
  $d u D $.
  $d j ph $.
  $d t ph $.
  $d k ph $.
  rmangnear2.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmangnear2.2 $e |- ( ph -> F : A --> CC ) $.
  rmangnear2.3 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmangnear2.4 $e |- ( ph -> P e. A ) $.
  rmangnear2.5 $e |- ( ph -> T e. RR+ ) $.
  rmangnear2.6 $e |- ( ph -> X e. RR ) $.
  rmangnear2.7 $e |- ( ph -> Y e. RR ) $.
  rmangnear2.8 $e |- ( ph -> R e. RR+ ) $.
  rmangnear2.9 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) )
    /\ ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } C_ A ) $.
  rmangnear2.10 $e |- ( ph -> P e. { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R
    ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } ) $.
  rmangnear2.11 $e |- ( ph -> R < ( D / 2 ) ) $.
  rmangnear2.12 $e |- ( ph -> D e. RR+ ) $.
  rmangnear2.13 $e |- ( ph -> A. u e. ( A \ { P } ) ( ( u =/= P /\ ( abs ` ( u
    - P ) ) < D ) -> ( abs ` ( ( ( w e. ( A \ { P } ) |-> ( ( ( F ` w ) - ( F
    ` P ) ) / ( w - P ) ) ) ` u ) - ( ( CC _D F ) ` P ) ) ) < ( ( T / 4 ) / 2
    ) ) ) $.
  $( The four edge lengths give a quadratic estimate for the circulation,
    since the affine part cancels. $)
  rmangnear2 $p |- ( ph -> ( abs ` ( ( S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i
    x. Y ) ) ) _d t - S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. ( Y + R ) ) )
    ) _d t ) + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( F ` ( ( X + R ) + ( _i x. t
    ) ) ) _d t - S. ( Y [,] ( Y + R ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) )
    ) <_ ( T x. ( R ^ 2 ) ) ) $=
    wph vz vt cA cP cR cT vj cF cX cY rmangnear2.1 rmangnear2.2 rmangnear2.3
      rmangnear2.4 rmangnear2.5 rmangnear2.6 rmangnear2.7 rmangnear2.8
      rmangnear2.9 wph vz vw vu cA cD cP cR cT vj cF cX cY rmangnear2.1
      rmangnear2.2 rmangnear2.3 rmangnear2.4 rmangnear2.5 rmangnear2.6
      rmangnear2.7 rmangnear2.8 rmangnear2.9 rmangnear2.10 rmangnear2.11
      rmangnear2.12 rmangnear2.13 rmangnear rmlinearbound $.
$}
${
  $d A t $.
  $d A u $.
  $d A v $.
  $d A x $.
  $d B t $.
  $d B u $.
  $d B v $.
  $d B x $.
  $d C t $.
  $d C u $.
  $d C v $.
  $d C x $.
  $d D t $.
  $d D u $.
  $d D v $.
  $d D x $.
  $d e t $.
  $d e u $.
  $d e v $.
  $d e x $.
  $d ph w $.
  $d ph x $.
  $d ph y $.
  $d ph z $.
  $d ps x $.
  $d t u $.
  $d t v $.
  $d t w $.
  $d t x $.
  $d t y $.
  $d t z $.
  $d u v $.
  $d u w $.
  $d u x $.
  $d u y $.
  $d u z $.
  $d v w $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d w x $.
  $d w y $.
  $d w z $.
  $d x y $.
  $d x z $.
  $d y z $.
  rmwide068.1 $e |- ( ( ( ( ph /\ y e. RR ) /\ w e. RR ) /\ z e. RR+ ) -> C e.
    ( TopOpen ` CCfld ) ) $.
  rmwide068.2 $e |- ( ( ( ( ph /\ y e. RR ) /\ w e. RR ) /\ z e. RR+ ) -> A :
    C --> CC ) $.
  rmwide068.3 $e |- ( ( ( ( ph /\ y e. RR ) /\ w e. RR ) /\ z e. RR+ ) -> C C_
    dom ( CC _D A ) ) $.
  rmwide068.4 $e |- ( ( ( ( ph /\ y e. RR ) /\ w e. RR ) /\ z e. RR+ ) -> D e.
    C ) $.
  rmwide068.5 $e |- ( ( ( ( ph /\ y e. RR ) /\ w e. RR ) /\ z e. RR+ ) -> B e.
    RR+ ) $.
  rmwide068.6 $e |- ( ( ( ( ph /\ y e. RR ) /\ w e. RR ) /\ z e. RR+ ) -> y e.
    RR ) $.
  rmwide068.7 $e |- ( ( ( ( ph /\ y e. RR ) /\ w e. RR ) /\ z e. RR+ ) -> w e.
    RR ) $.
  rmwide068.8 $e |- ( ( ( ( ph /\ y e. RR ) /\ w e. RR ) /\ z e. RR+ ) -> z e.
    RR+ ) $.
  rmwide068.9 $e |- ( ( ( ( ( ph /\ y e. RR ) /\ w e. RR ) /\ z e. RR+ ) /\ ps
    ) -> ( { v e. CC | ( ( Re ` v ) e. ( y [,] ( y + z ) ) /\ ( Im ` v ) e. (
    w [,] ( w + z ) ) ) } C_ C /\ D e. { v e. CC | ( ( Re ` v ) e. ( y [,] ( y
    + z ) ) /\ ( Im ` v ) e. ( w [,] ( w + z ) ) ) } /\ z < ( e / 2 ) ) ) $.
  rmwide068.10 $e |- ( ( ( ( ( ph /\ y e. RR ) /\ w e. RR ) /\ z e. RR+ ) /\
    ps ) -> ( e e. RR+ /\ A. t e. ( C \ { D } ) ( ( t =/= D /\ ( abs ` ( t - D
    ) ) < e ) -> ( abs ` ( ( ( u e. ( C \ { D } ) |-> ( ( ( A ` u ) - ( A ` D
    ) ) / ( u - D ) ) ) ` t ) - ( ( CC _D A ) ` D ) ) ) < ( ( B / 4 ) / 2 ) )
    ) ) $.
  $( Shared derivation using ralrimiva, ralrimiva, rmrg384, rmangnear2,
    adantr. $)
  rmwide068 $p |- ( ph -> A. y e. RR A. w e. RR A. z e. RR+ ( ps -> ( abs ` (
    ( S. ( y [,] ( y + z ) ) ( A ` ( x + ( _i x. w ) ) ) _d x - S. ( y [,] ( y
    + z ) ) ( A ` ( x + ( _i x. ( w + z ) ) ) ) _d x ) + ( _i x. ( S. ( w [,]
    ( w + z ) ) ( A ` ( ( y + z ) + ( _i x. x ) ) ) _d x - S. ( w [,] ( w + z
    ) ) ( A ` ( y + ( _i x. x ) ) ) _d x ) ) ) ) <_ ( B x. ( z ^ 2 ) ) ) ) $=
    wph wps vx vy cv vy cv vz cv caddc co cicc co vx cv ci vw cv cmul co caddc
      co cA cfv citg vx vy cv vy cv vz cv caddc co cicc co vx cv ci vw cv vz
      cv caddc co cmul co caddc co cA cfv citg cmin co ci vx vw cv vw cv vz cv
      caddc co cicc co vy cv vz cv caddc co ci vx cv cmul co caddc co cA cfv
      citg vx vw cv vw cv vz cv caddc co cicc co vy cv ci vx cv cmul co caddc
      co cA cfv citg cmin co cmul co caddc co cabs cfv cB vz cv c2 cexp co
      cmul co cle wbr wi vz crp wral vw cr wral vy cr wph vy cv cr wcel wa wps
      vx vy cv vy cv vz cv caddc co cicc co vx cv ci vw cv cmul co caddc co cA
      cfv citg vx vy cv vy cv vz cv caddc co cicc co vx cv ci vw cv vz cv
      caddc co cmul co caddc co cA cfv citg cmin co ci vx vw cv vw cv vz cv
      caddc co cicc co vy cv vz cv caddc co ci vx cv cmul co caddc co cA cfv
      citg vx vw cv vw cv vz cv caddc co cicc co vy cv ci vx cv cmul co caddc
      co cA cfv citg cmin co cmul co caddc co cabs cfv cB vz cv c2 cexp co
      cmul co cle wbr wi vz crp wral vw cr wph vy cv cr wcel wa vw cv cr wcel
      wa wps vx vy cv vy cv vz cv caddc co cicc co vx cv ci vw cv cmul co
      caddc co cA cfv citg vx vy cv vy cv vz cv caddc co cicc co vx cv ci vw
      cv vz cv caddc co cmul co caddc co cA cfv citg cmin co ci vx vw cv vw cv
      vz cv caddc co cicc co vy cv vz cv caddc co ci vx cv cmul co caddc co cA
      cfv citg vx vw cv vw cv vz cv caddc co cicc co vy cv ci vx cv cmul co
      caddc co cA cfv citg cmin co cmul co caddc co cabs cfv cB vz cv c2 cexp
      co cmul co cle wbr vz crp wph vy cv cr wcel wa vw cv cr wcel wa vz cv
      crp wcel wa wps wa vv vu vt vx cC ve cv cD vz cv cB cA vy cv vw cv wph
      vy cv cr wcel wa vw cv cr wcel wa vz cv crp wcel wa cC ccnfld ctopn cfv
      wcel wps rmwide068.1 adantr wph vy cv cr wcel wa vw cv cr wcel wa vz cv
      crp wcel wa cC cc cA wf wps rmwide068.2 adantr wph vy cv cr wcel wa vw
      cv cr wcel wa vz cv crp wcel wa cC cc cA cdv co cdm wss wps rmwide068.3
      adantr wph vy cv cr wcel wa vw cv cr wcel wa vz cv crp wcel wa cD cC
      wcel wps rmwide068.4 adantr wph vy cv cr wcel wa vw cv cr wcel wa vz cv
      crp wcel wa cB crp wcel wps rmwide068.5 adantr wph vy cv cr wcel wa vw
      cv cr wcel wa vz cv crp wcel wa vy cv cr wcel wps rmwide068.6 adantr wph
      vy cv cr wcel wa vw cv cr wcel wa vz cv crp wcel wa vw cv cr wcel wps
      rmwide068.7 adantr wph vy cv cr wcel wa vw cv cr wcel wa vz cv crp wcel
      wa vz cv crp wcel wps rmwide068.8 adantr wph vy cv cr wcel wa vw cv cr
      wcel wa vz cv crp wcel wa wps wa vv cv cre cfv vy cv vy cv vz cv caddc
      co cicc co wcel vv cv cim cfv vw cv vw cv vz cv caddc co cicc co wcel wa
      vv cc crab cC wss cD vv cv cre cfv vy cv vy cv vz cv caddc co cicc co
      wcel vv cv cim cfv vw cv vw cv vz cv caddc co cicc co wcel wa vv cc crab
      wcel vz cv ve cv c2 cdiv co clt wbr rmwide068.9 simp1d wph vy cv cr wcel
      wa vw cv cr wcel wa vz cv crp wcel wa wps wa vv cv cre cfv vy cv vy cv
      vz cv caddc co cicc co wcel vv cv cim cfv vw cv vw cv vz cv caddc co
      cicc co wcel wa vv cc crab cC wss cD vv cv cre cfv vy cv vy cv vz cv
      caddc co cicc co wcel vv cv cim cfv vw cv vw cv vz cv caddc co cicc co
      wcel wa vv cc crab wcel vz cv ve cv c2 cdiv co clt wbr rmwide068.9
      simp2d wph vy cv cr wcel wa vw cv cr wcel wa vz cv crp wcel wa wps wa vv
      cv cre cfv vy cv vy cv vz cv caddc co cicc co wcel vv cv cim cfv vw cv
      vw cv vz cv caddc co cicc co wcel wa vv cc crab cC wss cD vv cv cre cfv
      vy cv vy cv vz cv caddc co cicc co wcel vv cv cim cfv vw cv vw cv vz cv
      caddc co cicc co wcel wa vv cc crab wcel vz cv ve cv c2 cdiv co clt wbr
      rmwide068.9 simp3d wph vy cv cr wcel wa vw cv cr wcel wa vz cv crp wcel
      wa wps wa ve cv crp wcel vt cv cD wne vt cv cD cmin co cabs cfv ve cv
      clt wbr wa vt cv vu cC cD csn cdif vu cv cA cfv cD cA cfv cmin co vu cv
      cD cmin co cdiv co cmpt cfv cD cc cA cdv co cfv cmin co cabs cfv cB c4
      cdiv co c2 cdiv co clt wbr wi vt cC cD csn cdif wral rmwide068.10 simpld
      wph vy cv cr wcel wa vw cv cr wcel wa vz cv crp wcel wa wps wa ve cv crp
      wcel vt cv cD wne vt cv cD cmin co cabs cfv ve cv clt wbr wa vt cv vu cC
      cD csn cdif vu cv cA cfv cD cA cfv cmin co vu cv cD cmin co cdiv co cmpt
      cfv cD cc cA cdv co cfv cmin co cabs cfv cB c4 cdiv co c2 cdiv co clt
      wbr wi vt cC cD csn cdif wral rmwide068.10 simprd rmangnear2 rmrg384
      ralrimiva ralrimiva $.
$}

${
  $d A e $.
  $d A t $.
  $d A u $.
  $d A x $.
  $d B e $.
  $d B t $.
  $d B u $.
  $d B x $.
  $d C e $.
  $d C t $.
  $d C u $.
  $d C x $.
  $d D e $.
  $d D t $.
  $d D u $.
  $d D x $.
  $d e t $.
  $d e u $.
  $d e v $.
  $d e w $.
  $d e x $.
  $d e y $.
  $d e z $.
  $d ph u $.
  $d ph w $.
  $d ph y $.
  $d ph z $.
  $d t u $.
  $d t v $.
  $d t w $.
  $d t x $.
  $d t y $.
  $d t z $.
  $d u v $.
  $d u w $.
  $d u x $.
  $d u y $.
  $d u z $.
  $d v x $.
  $d w x $.
  $d w y $.
  $d w z $.
  $d x y $.
  $d x z $.
  $d y z $.
  rmcut049.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmcut049.2 $e |- ( ph -> C : A --> CC ) $.
  rmcut049.3 $e |- ( ph -> A C_ dom ( CC _D C ) ) $.
  rmcut049.4 $e |- ( ph -> B e. A ) $.
  rmcut049.5 $e |- ( ph -> D e. RR+ ) $.
  rmcut049.6 $e |- ( ( ph /\ y e. RR ) -> ( v e. RR+ /\ A. e e. ( A \ { B } )
    ( ( e =/= B /\ ( abs ` ( e - B ) ) < v ) -> ( abs ` ( ( ( t e. ( A \ { B }
    ) |-> ( ( ( C ` t ) - ( C ` B ) ) / ( t - B ) ) ) ` e ) - ( ( CC _D C ) `
    B ) ) ) < ( ( D / 4 ) / 2 ) ) ) ) $.
  $( Shared derivation using rmwide068, adantr, adantr, adantr, adantr. $)
  rmcut049 $p |- ( ph -> A. y e. RR A. w e. RR A. z e. RR+ ( ( { x e. CC | ( (
    Re ` x ) e. ( y [,] ( y + z ) ) /\ ( Im ` x ) e. ( w [,] ( w + z ) ) ) }
    C_ A /\ B e. { x e. CC | ( ( Re ` x ) e. ( y [,] ( y + z ) ) /\ ( Im ` x )
    e. ( w [,] ( w + z ) ) ) } /\ z < ( v / 2 ) ) -> ( abs ` ( ( S. ( y [,] (
    y + z ) ) ( C ` ( u + ( _i x. w ) ) ) _d u - S. ( y [,] ( y + z ) ) ( C `
    ( u + ( _i x. ( w + z ) ) ) ) _d u ) + ( _i x. ( S. ( w [,] ( w + z ) ) (
    C ` ( ( y + z ) + ( _i x. u ) ) ) _d u - S. ( w [,] ( w + z ) ) ( C ` ( y
    + ( _i x. u ) ) ) _d u ) ) ) ) <_ ( D x. ( z ^ 2 ) ) ) ) $=
    wph vx cv cre cfv vy cv vy cv vz cv caddc co cicc co wcel vx cv cim cfv vw
      cv vw cv vz cv caddc co cicc co wcel wa vx cc crab cA wss cB vx cv cre
      cfv vy cv vy cv vz cv caddc co cicc co wcel vx cv cim cfv vw cv vw cv vz
      cv caddc co cicc co wcel wa vx cc crab wcel vz cv vv cv c2 cdiv co clt
      wbr w3a vu vy vz vw vx vt ve cC cD cA cB vv wph vy cv cr wcel wa vw cv
      cr wcel wa cA ccnfld ctopn cfv wcel vz cv crp wcel wph vy cv cr wcel wa
      cA ccnfld ctopn cfv wcel vw cv cr wcel wph cA ccnfld ctopn cfv wcel vy
      cv cr wcel rmcut049.1 adantr adantr adantr wph vy cv cr wcel wa vw cv cr
      wcel wa cA cc cC wf vz cv crp wcel wph vy cv cr wcel wa cA cc cC wf vw
      cv cr wcel wph cA cc cC wf vy cv cr wcel rmcut049.2 adantr adantr adantr
      wph vy cv cr wcel wa vw cv cr wcel wa cA cc cC cdv co cdm wss vz cv crp
      wcel wph vy cv cr wcel wa cA cc cC cdv co cdm wss vw cv cr wcel wph cA
      cc cC cdv co cdm wss vy cv cr wcel rmcut049.3 adantr adantr adantr wph
      vy cv cr wcel wa vw cv cr wcel wa cB cA wcel vz cv crp wcel wph vy cv cr
      wcel wa cB cA wcel vw cv cr wcel wph cB cA wcel vy cv cr wcel rmcut049.4
      adantr adantr adantr wph vy cv cr wcel wa vw cv cr wcel wa cD crp wcel
      vz cv crp wcel wph vy cv cr wcel wa cD crp wcel vw cv cr wcel wph cD crp
      wcel vy cv cr wcel rmcut049.5 adantr adantr adantr wph vy cv cr wcel wa
      vw cv cr wcel wa vy cv cr wcel vz cv crp wcel wph vy cv cr wcel wa vy cv
      cr wcel vw cv cr wcel wph vy cv cr wcel simpr adantr adantr wph vy cv cr
      wcel wa vw cv cr wcel wa vw cv cr wcel vz cv crp wcel wph vy cv cr wcel
      wa vw cv cr wcel simpr adantr wph vy cv cr wcel wa vw cv cr wcel wa vz
      cv crp wcel simpr wph vy cv cr wcel wa vw cv cr wcel wa vz cv crp wcel
      wa vx cv cre cfv vy cv vy cv vz cv caddc co cicc co wcel vx cv cim cfv
      vw cv vw cv vz cv caddc co cicc co wcel wa vx cc crab cA wss cB vx cv
      cre cfv vy cv vy cv vz cv caddc co cicc co wcel vx cv cim cfv vw cv vw
      cv vz cv caddc co cicc co wcel wa vx cc crab wcel vz cv vv cv c2 cdiv co
      clt wbr w3a simpr wph vy cv cr wcel wa vw cv cr wcel wa vz cv crp wcel
      wa vv cv crp wcel ve cv cB wne ve cv cB cmin co cabs cfv vv cv clt wbr
      wa ve cv vt cA cB csn cdif vt cv cC cfv cB cC cfv cmin co vt cv cB cmin
      co cdiv co cmpt cfv cB cc cC cdv co cfv cmin co cabs cfv cD c4 cdiv co
      c2 cdiv co clt wbr wi ve cA cB csn cdif wral wa vx cv cre cfv vy cv vy
      cv vz cv caddc co cicc co wcel vx cv cim cfv vw cv vw cv vz cv caddc co
      cicc co wcel wa vx cc crab cA wss cB vx cv cre cfv vy cv vy cv vz cv
      caddc co cicc co wcel vx cv cim cfv vw cv vw cv vz cv caddc co cicc co
      wcel wa vx cc crab wcel vz cv vv cv c2 cdiv co clt wbr w3a wph vy cv cr
      wcel wa vw cv cr wcel wa vv cv crp wcel ve cv cB wne ve cv cB cmin co
      cabs cfv vv cv clt wbr wa ve cv vt cA cB csn cdif vt cv cC cfv cB cC cfv
      cmin co vt cv cB cmin co cdiv co cmpt cfv cB cc cC cdv co cfv cmin co
      cabs cfv cD c4 cdiv co c2 cdiv co clt wbr wi ve cA cB csn cdif wral wa
      vz cv crp wcel wph vy cv cr wcel wa vv cv crp wcel ve cv cB wne ve cv cB
      cmin co cabs cfv vv cv clt wbr wa ve cv vt cA cB csn cdif vt cv cC cfv
      cB cC cfv cmin co vt cv cB cmin co cdiv co cmpt cfv cB cc cC cdv co cfv
      cmin co cabs cfv cD c4 cdiv co c2 cdiv co clt wbr wi ve cA cB csn cdif
      wral wa vw cv cr wcel rmcut049.6 adantr adantr adantr rmwide068 $.
$}


${
  $d t z x y r e w d u $.
  $d t A $.
  $d t F $.
  $d t P $.
  $d t T $.
  $d z A $.
  $d z F $.
  $d z P $.
  $d z T $.
  $d x A $.
  $d x F $.
  $d x P $.
  $d x T $.
  $d y A $.
  $d y F $.
  $d y P $.
  $d y T $.
  $d r A $.
  $d r F $.
  $d r P $.
  $d r T $.
  $d e A $.
  $d e F $.
  $d e P $.
  $d e T $.
  $d w A $.
  $d w F $.
  $d w P $.
  $d w T $.
  $d d A $.
  $d d F $.
  $d d P $.
  $d d T $.
  $d u A $.
  $d u F $.
  $d u P $.
  $d u T $.
  $( A single positive radius works uniformly over all sufficiently small
    squares containing this differentiability point. $)
  rmanglocal $p |- ( ( ( A e. ( TopOpen ` CCfld ) /\ F : A --> CC /\ A C_ dom
    ( CC _D F ) ) /\ ( P e. A /\ T e. RR+ ) ) -> E. e e. RR+ A. x e. RR A. y
    e. RR A. r e. RR+ ( ( { z e. CC | ( ( Re ` z ) e. ( x [,] ( x + r ) ) /\ (
    Im ` z ) e. ( y [,] ( y + r ) ) ) } C_ A /\ P e. { z e. CC | ( ( Re ` z )
    e. ( x [,] ( x + r ) ) /\ ( Im ` z ) e. ( y [,] ( y + r ) ) ) } /\ r < e )
    -> ( abs ` ( ( S. ( x [,] ( x + r ) ) ( F ` ( t + ( _i x. y ) ) ) _d t -
    S. ( x [,] ( x + r ) ) ( F ` ( t + ( _i x. ( y + r ) ) ) ) _d t ) + ( _i
    x. ( S. ( y [,] ( y + r ) ) ( F ` ( ( x + r ) + ( _i x. t ) ) ) _d t - S.
    ( y [,] ( y + r ) ) ( F ` ( x + ( _i x. t ) ) ) _d t ) ) ) ) <_ ( T x. ( r
    ^ 2 ) ) ) ) $=
    cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA
      wcel cT crp wcel wa wa vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt
      wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP
      cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv
      co c2 cdiv co clt wbr wi vu cA cP csn cdif wral vz cv cre cfv vx cv vx
      cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co
      cicc co wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv
      caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co
      wcel wa vz cc crab wcel vr cv ve cv clt wbr w3a vt vx cv vx cv vr cv
      caddc co cicc co vt cv ci vy cv cmul co caddc co cF cfv citg vt vx cv vx
      cv vr cv caddc co cicc co vt cv ci vy cv vr cv caddc co cmul co caddc co
      cF cfv citg cmin co ci vt vy cv vy cv vr cv caddc co cicc co vx cv vr cv
      caddc co ci vt cv cmul co caddc co cF cfv citg vt vy cv vy cv vr cv
      caddc co cicc co vx cv ci vt cv cmul co caddc co cF cfv citg cmin co
      cmul co caddc co cabs cfv cT vr cv c2 cexp co cmul co cle wbr wi vr crp
      wral vy cr wral vx cr wral ve crp wrex vd crp cA ccnfld ctopn cfv wcel
      cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vw
      vu cA cP cT c4 cdiv co c2 cdiv co cF vd cA ccnfld ctopn cfv wcel cA cc
      cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa cA ccnfld
      ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss cA ccnfld ctopn cfv
      wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa
      simpl simp1d cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm
      wss w3a cP cA wcel cT crp wcel wa wa cA ccnfld ctopn cfv wcel cA cc cF
      wf cA cc cF cdv co cdm wss cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF
      cdv co cdm wss w3a cP cA wcel cT crp wcel wa simpl simp2d cA ccnfld
      ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp
      wcel wa wa cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss
      cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA
      wcel cT crp wcel wa simpl simp3d cA ccnfld ctopn cfv wcel cA cc cF wf cA
      cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa cP cA wcel cT crp
      wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP
      cA wcel cT crp wcel wa simpr simpld cA ccnfld ctopn cfv wcel cA cc cF wf
      cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa cT c4 cdiv co
      c2 cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP
      cA wcel cT crp wcel wa wa cT c4 cA ccnfld ctopn cfv wcel cA cc cF wf cA
      cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa cP cA wcel cT crp
      wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP
      cA wcel cT crp wcel wa simpr simprd 4rp rmws056 2rp rmws056 rmangapprox
      cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA
      wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs
      cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin
      co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs
      cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vd
      cv c2 cdiv co crp wcel vz cv cre cfv vx cv vx cv vr cv caddc co cicc co
      wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab
      cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv
      cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr cv
      vd cv c2 cdiv co clt wbr w3a vt vx cv vx cv vr cv caddc co cicc co vt cv
      ci vy cv cmul co caddc co cF cfv citg vt vx cv vx cv vr cv caddc co cicc
      co vt cv ci vy cv vr cv caddc co cmul co caddc co cF cfv citg cmin co ci
      vt vy cv vy cv vr cv caddc co cicc co vx cv vr cv caddc co ci vt cv cmul
      co caddc co cF cfv citg vt vy cv vy cv vr cv caddc co cicc co vx cv ci
      vt cv cmul co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT
      vr cv c2 cexp co cmul co cle wbr wi vr crp wral vy cr wral vx cr wral vz
      cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv
      vy cv vr cv caddc co cicc co wcel wa vz cc crab cA wss cP vz cv cre cfv
      vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv
      caddc co cicc co wcel wa vz cc crab wcel vr cv ve cv clt wbr w3a vt vx
      cv vx cv vr cv caddc co cicc co vt cv ci vy cv cmul co caddc co cF cfv
      citg vt vx cv vx cv vr cv caddc co cicc co vt cv ci vy cv vr cv caddc co
      cmul co caddc co cF cfv citg cmin co ci vt vy cv vy cv vr cv caddc co
      cicc co vx cv vr cv caddc co ci vt cv cmul co caddc co cF cfv citg vt vy
      cv vy cv vr cv caddc co cicc co vx cv ci vt cv cmul co caddc co cF cfv
      citg cmin co cmul co caddc co cabs cfv cT vr cv c2 cexp co cmul co cle
      wbr wi vr crp wral vy cr wral vx cr wral ve crp wrex cA ccnfld ctopn cfv
      wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa
      wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr
      wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin
      co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co
      c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vd cv c2 cA ccnfld
      ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp
      wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv
      clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv
      cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4
      cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral simprl 2rp rmws056
      cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA
      wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs
      cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin
      co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs
      cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vz
      vx vr vy vd vt vw cA cP cF cT vu cA ccnfld ctopn cfv wcel cA cc cF wf cA
      cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa cA ccnfld ctopn
      cfv wcel vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt
      wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP
      cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv
      co c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa cA ccnfld ctopn cfv
      wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa
      wa cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss cA
      ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel
      cT crp wcel wa simpl simp1d adantr cA ccnfld ctopn cfv wcel cA cc cF wf
      cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa cA cc cF wf vd
      cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu
      cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co
      cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2
      cdiv co clt wbr wi vu cA cP csn cdif wral wa cA ccnfld ctopn cfv wcel cA
      cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa cA
      ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss cA ccnfld
      ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp
      wcel wa simpl simp2d adantr cA ccnfld ctopn cfv wcel cA cc cF wf cA cc
      cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa cA cc cF cdv co cdm
      wss vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr
      wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin
      co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co
      c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa cA ccnfld ctopn cfv wcel
      cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa cA
      ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss cA ccnfld
      ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp
      wcel wa simpl simp3d adantr cA ccnfld ctopn cfv wcel cA cc cF wf cA cc
      cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa cP cA wcel vd cv crp
      wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA
      cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt
      wbr wi vu cA cP csn cdif wral wa cA ccnfld ctopn cfv wcel cA cc cF wf cA
      cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa cP cA wcel cT crp
      wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP
      cA wcel cT crp wcel wa simpr simpld adantr cA ccnfld ctopn cfv wcel cA
      cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa cT crp
      wcel vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr
      wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin
      co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co
      c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa cA ccnfld ctopn cfv wcel
      cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa cP
      cA wcel cT crp wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co
      cdm wss w3a cP cA wcel cT crp wcel wa simpr simprd adantr cA ccnfld
      ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp
      wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv
      clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv
      cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4
      cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vd cv crp
      wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA
      cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt
      wbr wi vu cA cP csn cdif wral wa vx cv cr wcel cA ccnfld ctopn cfv wcel
      cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd
      cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu
      cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co
      cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2
      cdiv co clt wbr wi vu cA cP csn cdif wral wa simpr adantr rmcut049 vz cv
      cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy
      cv vr cv caddc co cicc co wcel wa vz cc crab cA wss cP vz cv cre cfv vx
      cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv
      caddc co cicc co wcel wa vz cc crab wcel vr cv ve cv clt wbr w3a vt vx
      cv vx cv vr cv caddc co cicc co vt cv ci vy cv cmul co caddc co cF cfv
      citg vt vx cv vx cv vr cv caddc co cicc co vt cv ci vy cv vr cv caddc co
      cmul co caddc co cF cfv citg cmin co ci vt vy cv vy cv vr cv caddc co
      cicc co vx cv vr cv caddc co ci vt cv cmul co caddc co cF cfv citg vt vy
      cv vy cv vr cv caddc co cicc co vx cv ci vt cv cmul co caddc co cF cfv
      citg cmin co cmul co caddc co cabs cfv cT vr cv c2 cexp co cmul co cle
      wbr wi vr crp wral vy cr wral vx cr wral vz cv cre cfv vx cv vx cv vr cv
      caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co
      wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co
      cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz
      cc crab wcel vr cv vd cv c2 cdiv co clt wbr w3a vt vx cv vx cv vr cv
      caddc co cicc co vt cv ci vy cv cmul co caddc co cF cfv citg vt vx cv vx
      cv vr cv caddc co cicc co vt cv ci vy cv vr cv caddc co cmul co caddc co
      cF cfv citg cmin co ci vt vy cv vy cv vr cv caddc co cicc co vx cv vr cv
      caddc co ci vt cv cmul co caddc co cF cfv citg vt vy cv vy cv vr cv
      caddc co cicc co vx cv ci vt cv cmul co caddc co cF cfv citg cmin co
      cmul co caddc co cabs cfv cT vr cv c2 cexp co cmul co cle wbr wi vr crp
      wral vy cr wral vx cr wral ve vd cv c2 cdiv co crp vz cv cre cfv vx cv
      vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc
      co cicc co wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv
      caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co
      wcel wa vz cc crab wcel vr cv ve cv clt wbr w3a vt vx cv vx cv vr cv
      caddc co cicc co vt cv ci vy cv cmul co caddc co cF cfv citg vt vx cv vx
      cv vr cv caddc co cicc co vt cv ci vy cv vr cv caddc co cmul co caddc co
      cF cfv citg cmin co ci vt vy cv vy cv vr cv caddc co cicc co vx cv vr cv
      caddc co ci vt cv cmul co caddc co cF cfv citg vt vy cv vy cv vr cv
      caddc co cicc co vx cv ci vt cv cmul co caddc co cF cfv citg cmin co
      cmul co caddc co cabs cfv cT vr cv c2 cexp co cmul co cle wbr wi vr crp
      wral vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv
      vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab cA wss cP vz cv
      cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy
      cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr cv vd cv c2 cdiv co
      clt wbr w3a vt vx cv vx cv vr cv caddc co cicc co vt cv ci vy cv cmul co
      caddc co cF cfv citg vt vx cv vx cv vr cv caddc co cicc co vt cv ci vy
      cv vr cv caddc co cmul co caddc co cF cfv citg cmin co ci vt vy cv vy cv
      vr cv caddc co cicc co vx cv vr cv caddc co ci vt cv cmul co caddc co cF
      cfv citg vt vy cv vy cv vr cv caddc co cicc co vx cv ci vt cv cmul co
      caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT vr cv c2 cexp
      co cmul co cle wbr wi vr crp wral vy vx ve cv vd cv c2 cdiv co cr cr ve
      cv vd cv c2 cdiv co wceq vz cv cre cfv vx cv vx cv vr cv caddc co cicc
      co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc
      crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz
      cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr
      cv ve cv clt wbr w3a vt vx cv vx cv vr cv caddc co cicc co vt cv ci vy
      cv cmul co caddc co cF cfv citg vt vx cv vx cv vr cv caddc co cicc co vt
      cv ci vy cv vr cv caddc co cmul co caddc co cF cfv citg cmin co ci vt vy
      cv vy cv vr cv caddc co cicc co vx cv vr cv caddc co ci vt cv cmul co
      caddc co cF cfv citg vt vy cv vy cv vr cv caddc co cicc co vx cv ci vt
      cv cmul co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT vr
      cv c2 cexp co cmul co cle wbr wi vz cv cre cfv vx cv vx cv vr cv caddc
      co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa
      vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co
      wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab
      wcel vr cv vd cv c2 cdiv co clt wbr w3a vt vx cv vx cv vr cv caddc co
      cicc co vt cv ci vy cv cmul co caddc co cF cfv citg vt vx cv vx cv vr cv
      caddc co cicc co vt cv ci vy cv vr cv caddc co cmul co caddc co cF cfv
      citg cmin co ci vt vy cv vy cv vr cv caddc co cicc co vx cv vr cv caddc
      co ci vt cv cmul co caddc co cF cfv citg vt vy cv vy cv vr cv caddc co
      cicc co vx cv ci vt cv cmul co caddc co cF cfv citg cmin co cmul co
      caddc co cabs cfv cT vr cv c2 cexp co cmul co cle wbr wi vr crp ve cv vd
      cv c2 cdiv co wceq vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel
      vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab cA
      wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim
      cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr cv ve
      cv clt wbr w3a vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz
      cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab cA wss
      cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv
      vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr cv vd cv
      c2 cdiv co clt wbr w3a vt vx cv vx cv vr cv caddc co cicc co vt cv ci vy
      cv cmul co caddc co cF cfv citg vt vx cv vx cv vr cv caddc co cicc co vt
      cv ci vy cv vr cv caddc co cmul co caddc co cF cfv citg cmin co ci vt vy
      cv vy cv vr cv caddc co cicc co vx cv vr cv caddc co ci vt cv cmul co
      caddc co cF cfv citg vt vy cv vy cv vr cv caddc co cicc co vx cv ci vt
      cv cmul co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT vr
      cv c2 cexp co cmul co cle wbr ve cv vd cv c2 cdiv co wceq vr cv ve cv
      clt wbr vr cv vd cv c2 cdiv co clt wbr vz cv cre cfv vx cv vx cv vr cv
      caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co
      wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co
      cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz
      cc crab wcel ve cv vd cv c2 cdiv co vr cv clt breq2 3anbi3d imbi1d
      ralbidv rmts378 rspcev syl2anc rexlimddv $.
  rmanlocal.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanlocal.2 $e |- ( ph -> F : A --> CC ) $.
  rmanlocal.3 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmanlocal.4 $e |- ( ph -> P e. A ) $.
  rmanlocal.5 $e |- ( ph -> T e. RR+ ) $.
  $( Local Goursat estimate for a holomorphic map, with an arbitrary positive
    tolerance. $)
  rmanlocal $p |- ( ph -> E. e e. RR+ A. x e. RR A. y e. RR A. r e. RR+ ( ( {
    z e. CC | ( ( Re ` z ) e. ( x [,] ( x + r ) ) /\ ( Im ` z ) e. ( y [,] ( y
    + r ) ) ) } C_ A /\ P e. { z e. CC | ( ( Re ` z ) e. ( x [,] ( x + r ) )
    /\ ( Im ` z ) e. ( y [,] ( y + r ) ) ) } /\ r < e ) -> ( abs ` ( ( S. ( x
    [,] ( x + r ) ) ( F ` ( t + ( _i x. y ) ) ) _d t - S. ( x [,] ( x + r ) )
    ( F ` ( t + ( _i x. ( y + r ) ) ) ) _d t ) + ( _i x. ( S. ( y [,] ( y + r
    ) ) ( F ` ( ( x + r ) + ( _i x. t ) ) ) _d t - S. ( y [,] ( y + r ) ) ( F
    ` ( x + ( _i x. t ) ) ) _d t ) ) ) ) <_ ( T x. ( r ^ 2 ) ) ) ) $=
    wph cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA
      wcel cT crp wcel wa vz cv cre cfv vx cv vx cv vr cv caddc co cicc co
      wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab
      cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv
      cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr cv
      ve cv clt wbr w3a vt vx cv vx cv vr cv caddc co cicc co vt cv ci vy cv
      cmul co caddc co cF cfv citg vt vx cv vx cv vr cv caddc co cicc co vt cv
      ci vy cv vr cv caddc co cmul co caddc co cF cfv citg cmin co ci vt vy cv
      vy cv vr cv caddc co cicc co vx cv vr cv caddc co ci vt cv cmul co caddc
      co cF cfv citg vt vy cv vy cv vr cv caddc co cicc co vx cv ci vt cv cmul
      co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT vr cv c2
      cexp co cmul co cle wbr wi vr crp wral vy cr wral vx cr wral ve crp wrex
      wph cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss
      rmanlocal.1 rmanlocal.2 rmanlocal.3 3jca wph cP cA wcel cT crp wcel
      rmanlocal.4 rmanlocal.5 jca vx vy vz vt cA cP cT ve cF vr rmanglocal
      syl2anc $.
$}
