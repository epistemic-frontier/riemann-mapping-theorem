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
      cA wcel cT crp wcel wa simpr simprd c4 crp wcel cA ccnfld ctopn cfv wcel
      cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa 4rp
      a1i rpdivcld c2 crp wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF
      cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa 2rp a1i rpdivcld
      rmangapprox cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss
      w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP
      cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv
      cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv
      cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif
      wral wa wa vd cv c2 cdiv co crp wcel vz cv cre cfv vx cv vx cv vr cv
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
      wral vy cr wral vx cr wral vz cv cre cfv vx cv vx cv vr cv caddc co cicc
      co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc
      crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz
      cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr
      cv ve cv clt wbr w3a vt vx cv vx cv vr cv caddc co cicc co vt cv ci vy
      cv cmul co caddc co cF cfv citg vt vx cv vx cv vr cv caddc co cicc co vt
      cv ci vy cv vr cv caddc co cmul co caddc co cF cfv citg cmin co ci vt vy
      cv vy cv vr cv caddc co cicc co vx cv vr cv caddc co ci vt cv cmul co
      caddc co cF cfv citg vt vy cv vy cv vr cv caddc co cicc co vx cv ci vt
      cv cmul co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT vr
      cv c2 cexp co cmul co cle wbr wi vr crp wral vy cr wral vx cr wral ve
      crp wrex cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss
      w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP
      cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv
      cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv
      cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif
      wral wa wa vd cv c2 cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co
      cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu
      cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF
      cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co
      cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn
      cdif wral simprl c2 crp wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA cc
      cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv
      cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn
      cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP
      cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu
      cA cP csn cdif wral wa wa 2rp a1i rpdivcld cA ccnfld ctopn cfv wcel cA
      cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv
      crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv
      vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv
      co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv
      co clt wbr wi vu cA cP csn cdif wral wa wa vz cv cre cfv vx cv vx cv vr
      cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc
      co wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co
      cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz
      cc crab wcel vr cv vd cv c2 cdiv co clt wbr w3a vt vx cv vx cv vr cv
      caddc co cicc co vt cv ci vy cv cmul co caddc co cF cfv citg vt vx cv vx
      cv vr cv caddc co cicc co vt cv ci vy cv vr cv caddc co cmul co caddc co
      cF cfv citg cmin co ci vt vy cv vy cv vr cv caddc co cicc co vx cv vr cv
      caddc co ci vt cv cmul co caddc co cF cfv citg vt vy cv vy cv vr cv
      caddc co cicc co vx cv ci vt cv cmul co caddc co cF cfv citg cmin co
      cmul co caddc co cabs cfv cT vr cv c2 cexp co cmul co cle wbr wi vr crp
      wral vy cr wral vx cr cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv
      co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne
      vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv
      cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv
      co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn
      cdif wral wa wa vx cv cr wcel wa vz cv cre cfv vx cv vx cv vr cv caddc
      co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa
      vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co
      wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab
      wcel vr cv vd cv c2 cdiv co clt wbr w3a vt vx cv vx cv vr cv caddc co
      cicc co vt cv ci vy cv cmul co caddc co cF cfv citg vt vx cv vx cv vr cv
      caddc co cicc co vt cv ci vy cv vr cv caddc co cmul co caddc co cF cfv
      citg cmin co ci vt vy cv vy cv vr cv caddc co cicc co vx cv vr cv caddc
      co ci vt cv cmul co caddc co cF cfv citg vt vy cv vy cv vr cv caddc co
      cicc co vx cv ci vt cv cmul co caddc co cF cfv citg cmin co cmul co
      caddc co cabs cfv cT vr cv c2 cexp co cmul co cle wbr wi vr crp wral vy
      cr cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP
      cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin co
      cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv
      cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co
      cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa
      wa vx cv cr wcel wa vy cv cr wcel wa vz cv cre cfv vx cv vx cv vr cv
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
      cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA
      wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs
      cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin
      co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs
      cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vx
      cv cr wcel wa vy cv cr wcel wa vr cv crp wcel wa vz cv cre cfv vx cv vx
      cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co
      cicc co wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv
      caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co
      wcel wa vz cc crab wcel vr cv vd cv c2 cdiv co clt wbr w3a vt vx cv vx
      cv vr cv caddc co cicc co vt cv ci vy cv cmul co caddc co cF cfv citg vt
      vx cv vx cv vr cv caddc co cicc co vt cv ci vy cv vr cv caddc co cmul co
      caddc co cF cfv citg cmin co ci vt vy cv vy cv vr cv caddc co cicc co vx
      cv vr cv caddc co ci vt cv cmul co caddc co cF cfv citg vt vy cv vy cv
      vr cv caddc co cicc co vx cv ci vt cv cmul co caddc co cF cfv citg cmin
      co cmul co caddc co cabs cfv cT vr cv c2 cexp co cmul co cle wbr cA
      ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel
      cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv
      vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co
      vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv
      cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vx cv
      cr wcel wa vy cv cr wcel wa vr cv crp wcel wa vz cv cre cfv vx cv vx cv
      vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co
      cicc co wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv
      caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co
      wcel wa vz cc crab wcel vr cv vd cv c2 cdiv co clt wbr w3a wa vz vw vu
      vt cA vd cv cP vr cv cT cF vx cv vy cv cA ccnfld ctopn cfv wcel cA cc cF
      wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp
      wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA
      cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt
      wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa vr
      cv crp wcel wa cA ccnfld ctopn cfv wcel vz cv cre cfv vx cv vx cv vr cv
      caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co
      wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co
      cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz
      cc crab wcel vr cv vd cv c2 cdiv co clt wbr w3a cA ccnfld ctopn cfv wcel
      cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd
      cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu
      cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co
      cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2
      cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel wa vy cv
      cr wcel wa cA ccnfld ctopn cfv wcel vr cv crp wcel cA ccnfld ctopn cfv
      wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa
      wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr
      wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin
      co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co
      c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel wa cA
      ccnfld ctopn cfv wcel vy cv cr wcel cA ccnfld ctopn cfv wcel cA cc cF wf
      cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel
      vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP
      csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt
      wbr wi vu cA cP csn cdif wral wa wa cA ccnfld ctopn cfv wcel vx cv cr
      wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP
      cA wcel cT crp wcel wa wa cA ccnfld ctopn cfv wcel vd cv crp wcel vu cv
      cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn
      cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP
      cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu
      cA cP csn cdif wral wa cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv
      co cdm wss w3a cP cA wcel cT crp wcel wa wa cA ccnfld ctopn cfv wcel cA
      cc cF wf cA cc cF cdv co cdm wss cA ccnfld ctopn cfv wcel cA cc cF wf cA
      cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa simpl simp1d adantr
      adantr adantr adantr adantr cA ccnfld ctopn cfv wcel cA cc cF wf cA cc
      cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv
      cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn
      cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP
      cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu
      cA cP csn cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa vr cv crp
      wcel wa cA cc cF wf vz cv cre cfv vx cv vx cv vr cv caddc co cicc co
      wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab
      cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv
      cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr cv
      vd cv c2 cdiv co clt wbr w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA cc
      cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv
      cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn
      cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP
      cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu
      cA cP csn cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa cA cc cF wf
      vr cv crp wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm
      wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv
      cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF
      cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co
      cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn
      cdif wral wa wa vx cv cr wcel wa cA cc cF wf vy cv cr wcel cA ccnfld
      ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp
      wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv
      clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv
      cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4
      cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa wa cA cc cF wf
      vx cv cr wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm
      wss w3a cP cA wcel cT crp wcel wa wa cA cc cF wf vd cv crp wcel vu cv cP
      wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif
      vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc
      cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA
      cP csn cdif wral wa cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co
      cdm wss w3a cP cA wcel cT crp wcel wa wa cA ccnfld ctopn cfv wcel cA cc
      cF wf cA cc cF cdv co cdm wss cA ccnfld ctopn cfv wcel cA cc cF wf cA cc
      cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa simpl simp2d adantr
      adantr adantr adantr adantr cA ccnfld ctopn cfv wcel cA cc cF wf cA cc
      cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv
      cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn
      cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP
      cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu
      cA cP csn cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa vr cv crp
      wcel wa cA cc cF cdv co cdm wss vz cv cre cfv vx cv vx cv vr cv caddc co
      cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz
      cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel
      vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel
      vr cv vd cv c2 cdiv co clt wbr w3a cA ccnfld ctopn cfv wcel cA cc cF wf
      cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel
      vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP
      csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt
      wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa cA
      cc cF cdv co cdm wss vr cv crp wcel cA ccnfld ctopn cfv wcel cA cc cF wf
      cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel
      vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP
      csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt
      wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel wa cA cc cF cdv co cdm
      wss vy cv cr wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co
      cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu
      cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF
      cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co
      cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn
      cdif wral wa wa cA cc cF cdv co cdm wss vx cv cr wcel cA ccnfld ctopn
      cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel
      wa wa cA cc cF cdv co cdm wss vd cv crp wcel vu cv cP wne vu cv cP cmin
      co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF
      cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin
      co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral
      wa cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP
      cA wcel cT crp wcel wa wa cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF
      cdv co cdm wss cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm
      wss w3a cP cA wcel cT crp wcel wa simpl simp3d adantr adantr adantr
      adantr adantr cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm
      wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv
      cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF
      cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co
      cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn
      cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa vr cv crp wcel wa cP
      cA wcel vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim
      cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab cA wss cP vz
      cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv
      vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr cv vd cv c2 cdiv
      co clt wbr w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm
      wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv
      cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF
      cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co
      cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn
      cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa cP cA wcel vr cv crp
      wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP
      cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin co
      cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv
      cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co
      cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa
      wa vx cv cr wcel wa cP cA wcel vy cv cr wcel cA ccnfld ctopn cfv wcel cA
      cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv
      crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv
      vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv
      co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv
      co clt wbr wi vu cA cP csn cdif wral wa wa cP cA wcel vx cv cr wcel cA
      ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel
      cT crp wcel wa wa cP cA wcel vd cv crp wcel vu cv cP wne vu cv cP cmin
      co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF
      cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin
      co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral
      wa cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP
      cA wcel cT crp wcel wa wa cP cA wcel cT crp wcel cA ccnfld ctopn cfv
      wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa
      simpr simpld adantr adantr adantr adantr adantr cA ccnfld ctopn cfv wcel
      cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd
      cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu
      cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co
      cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2
      cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel wa vy cv
      cr wcel wa vr cv crp wcel wa cT crp wcel vz cv cre cfv vx cv vx cv vr cv
      caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co
      wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co
      cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz
      cc crab wcel vr cv vd cv c2 cdiv co clt wbr w3a cA ccnfld ctopn cfv wcel
      cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd
      cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu
      cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co
      cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2
      cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel wa vy cv
      cr wcel wa cT crp wcel vr cv crp wcel cA ccnfld ctopn cfv wcel cA cc cF
      wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp
      wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA
      cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt
      wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel wa cT crp wcel vy cv
      cr wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a
      cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin
      co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF
      cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin
      co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral
      wa wa cT crp wcel vx cv cr wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA
      cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa cT crp wcel vd cv
      crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv
      vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv
      co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv
      co clt wbr wi vu cA cP csn cdif wral wa cA ccnfld ctopn cfv wcel cA cc
      cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa cP cA
      wcel cT crp wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co
      cdm wss w3a cP cA wcel cT crp wcel wa simpr simprd adantr adantr adantr
      adantr adantr cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm
      wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv
      cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF
      cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co
      cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn
      cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa vr cv crp wcel wa vx
      cv cr wcel vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv
      cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab cA wss cP
      vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy
      cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr cv vd cv c2
      cdiv co clt wbr w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co
      cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu
      cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF
      cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co
      cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn
      cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa vx cv cr wcel vr cv
      crp wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss
      w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP
      cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv
      cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv
      cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif
      wral wa wa vx cv cr wcel wa vx cv cr wcel vy cv cr wcel cA ccnfld ctopn
      cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel
      wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt
      wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP
      cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv
      co c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel
      simpr adantr adantr adantr cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF
      cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP
      wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif
      vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc
      cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA
      cP csn cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa vr cv crp wcel
      wa vy cv cr wcel vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel
      vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab cA
      wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim
      cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr cv vd
      cv c2 cdiv co clt wbr w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF
      cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP
      wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif
      vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc
      cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA
      cP csn cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa vy cv cr wcel
      vr cv crp wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm
      wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv
      cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF
      cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co
      cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn
      cdif wral wa wa vx cv cr wcel wa vy cv cr wcel simpr adantr adantr cA
      ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel
      cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv
      vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co
      vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv
      cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vx cv
      cr wcel wa vy cv cr wcel wa vr cv crp wcel wa vr cv crp wcel vz cv cre
      cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr
      cv caddc co cicc co wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx
      cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co
      cicc co wcel wa vz cc crab wcel vr cv vd cv c2 cdiv co clt wbr w3a cA
      ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel
      cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv
      vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co
      vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv
      cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vx cv
      cr wcel wa vy cv cr wcel wa vr cv crp wcel simpr adantr cA ccnfld ctopn
      cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel
      wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt
      wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP
      cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv
      co c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel wa
      vy cv cr wcel wa vr cv crp wcel wa vz cv cre cfv vx cv vx cv vr cv caddc
      co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa
      vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co
      wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab
      wcel vr cv vd cv c2 cdiv co clt wbr w3a wa vz cv cre cfv vx cv vx cv vr
      cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc
      co wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co
      cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz
      cc crab wcel vr cv vd cv c2 cdiv co clt wbr cA ccnfld ctopn cfv wcel cA
      cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv
      crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv
      vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv
      co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv
      co clt wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel wa vy cv cr
      wcel wa vr cv crp wcel wa vz cv cre cfv vx cv vx cv vr cv caddc co cicc
      co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc
      crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz
      cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr
      cv vd cv c2 cdiv co clt wbr w3a simpr simp1d cA ccnfld ctopn cfv wcel cA
      cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv
      crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv
      vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv
      co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv
      co clt wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel wa vy cv cr
      wcel wa vr cv crp wcel wa vz cv cre cfv vx cv vx cv vr cv caddc co cicc
      co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc
      crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz
      cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr
      cv vd cv c2 cdiv co clt wbr w3a wa vz cv cre cfv vx cv vx cv vr cv caddc
      co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa
      vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co
      wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab
      wcel vr cv vd cv c2 cdiv co clt wbr cA ccnfld ctopn cfv wcel cA cc cF wf
      cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel
      vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP
      csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt
      wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa vr
      cv crp wcel wa vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz
      cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab cA wss
      cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv
      vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr cv vd cv
      c2 cdiv co clt wbr w3a simpr simp2d cA ccnfld ctopn cfv wcel cA cc cF wf
      cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel
      vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP
      csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt
      wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa vr
      cv crp wcel wa vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz
      cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab cA wss
      cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv
      vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr cv vd cv
      c2 cdiv co clt wbr w3a wa vz cv cre cfv vx cv vx cv vr cv caddc co cicc
      co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc
      crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz
      cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr
      cv vd cv c2 cdiv co clt wbr cA ccnfld ctopn cfv wcel cA cc cF wf cA cc
      cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv
      cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn
      cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP
      cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu
      cA cP csn cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa vr cv crp
      wcel wa vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim
      cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab cA wss cP vz
      cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv
      vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr cv vd cv c2 cdiv
      co clt wbr w3a simpr simp3d cA ccnfld ctopn cfv wcel cA cc cF wf cA cc
      cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv
      cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn
      cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP
      cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu
      cA cP csn cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa vr cv crp
      wcel wa vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim
      cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab cA wss cP vz
      cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv
      vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr cv vd cv c2 cdiv
      co clt wbr w3a wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv
      vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co
      vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv
      cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral cA ccnfld
      ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp
      wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv
      clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv
      cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4
      cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel
      wa vy cv cr wcel wa vr cv crp wcel wa vd cv crp wcel vu cv cP wne vu cv
      cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF
      cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co
      cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn
      cdif wral wa vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv
      cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab cA wss cP
      vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy
      cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr cv vd cv c2
      cdiv co clt wbr w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co
      cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu
      cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF
      cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co
      cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn
      cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa vd cv crp wcel vu cv
      cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn
      cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP
      cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu
      cA cP csn cdif wral wa vr cv crp wcel cA ccnfld ctopn cfv wcel cA cc cF
      wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp
      wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA
      cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt
      wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel wa vd cv crp wcel vu
      cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn
      cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP
      cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu
      cA cP csn cdif wral wa vy cv cr wcel cA ccnfld ctopn cfv wcel cA cc cF
      wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp
      wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA
      cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt
      wbr wi vu cA cP csn cdif wral wa wa vd cv crp wcel vu cv cP wne vu cv cP
      cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv
      cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv
      cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif
      wral wa vx cv cr wcel cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv
      co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne
      vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv
      cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv
      co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn
      cdif wral wa simpr adantr adantr adantr adantr simpld cA ccnfld ctopn
      cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel
      wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt
      wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP
      cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv
      co c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel wa
      vy cv cr wcel wa vr cv crp wcel wa vz cv cre cfv vx cv vx cv vr cv caddc
      co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa
      vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co
      wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab
      wcel vr cv vd cv c2 cdiv co clt wbr w3a wa vd cv crp wcel vu cv cP wne
      vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv
      cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv
      co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn
      cdif wral cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss
      w3a cP cA wcel cT crp wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP
      cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv
      cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv
      cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif
      wral wa wa vx cv cr wcel wa vy cv cr wcel wa vr cv crp wcel wa vd cv crp
      wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA
      cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt
      wbr wi vu cA cP csn cdif wral wa vz cv cre cfv vx cv vx cv vr cv caddc
      co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa
      vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co
      wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab
      wcel vr cv vd cv c2 cdiv co clt wbr w3a cA ccnfld ctopn cfv wcel cA cc
      cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp wcel wa wa vd cv crp
      wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA
      cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co clt
      wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel wa vy cv cr wcel wa vd
      cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu
      cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co
      cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2
      cdiv co clt wbr wi vu cA cP csn cdif wral wa vr cv crp wcel cA ccnfld
      ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a cP cA wcel cT crp
      wcel wa wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv
      clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv
      cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4
      cdiv co c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa wa vx cv cr wcel
      wa vd cv crp wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr
      wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin
      co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co
      c2 cdiv co clt wbr wi vu cA cP csn cdif wral wa vy cv cr wcel cA ccnfld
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
      cdiv co clt wbr wi vu cA cP csn cdif wral wa simpr adantr adantr adantr
      adantr simprd rmangnear2 ex ralrimiva ralrimiva ralrimiva vz cv cre cfv
      vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv
      caddc co cicc co wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx cv
      vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co
      cicc co wcel wa vz cc crab wcel vr cv ve cv clt wbr w3a vt vx cv vx cv
      vr cv caddc co cicc co vt cv ci vy cv cmul co caddc co cF cfv citg vt vx
      cv vx cv vr cv caddc co cicc co vt cv ci vy cv vr cv caddc co cmul co
      caddc co cF cfv citg cmin co ci vt vy cv vy cv vr cv caddc co cicc co vx
      cv vr cv caddc co ci vt cv cmul co caddc co cF cfv citg vt vy cv vy cv
      vr cv caddc co cicc co vx cv ci vt cv cmul co caddc co cF cfv citg cmin
      co cmul co caddc co cabs cfv cT vr cv c2 cexp co cmul co cle wbr wi vr
      crp wral vy cr wral vx cr wral vz cv cre cfv vx cv vx cv vr cv caddc co
      cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz
      cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel
      vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel
      vr cv vd cv c2 cdiv co clt wbr w3a vt vx cv vx cv vr cv caddc co cicc co
      vt cv ci vy cv cmul co caddc co cF cfv citg vt vx cv vx cv vr cv caddc
      co cicc co vt cv ci vy cv vr cv caddc co cmul co caddc co cF cfv citg
      cmin co ci vt vy cv vy cv vr cv caddc co cicc co vx cv vr cv caddc co ci
      vt cv cmul co caddc co cF cfv citg vt vy cv vy cv vr cv caddc co cicc co
      vx cv ci vt cv cmul co caddc co cF cfv citg cmin co cmul co caddc co
      cabs cfv cT vr cv c2 cexp co cmul co cle wbr wi vr crp wral vy cr wral
      vx cr wral ve vd cv c2 cdiv co crp ve cv vd cv c2 cdiv co wceq vz cv cre
      cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr
      cv caddc co cicc co wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx
      cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co
      cicc co wcel wa vz cc crab wcel vr cv ve cv clt wbr w3a vt vx cv vx cv
      vr cv caddc co cicc co vt cv ci vy cv cmul co caddc co cF cfv citg vt vx
      cv vx cv vr cv caddc co cicc co vt cv ci vy cv vr cv caddc co cmul co
      caddc co cF cfv citg cmin co ci vt vy cv vy cv vr cv caddc co cicc co vx
      cv vr cv caddc co ci vt cv cmul co caddc co cF cfv citg vt vy cv vy cv
      vr cv caddc co cicc co vx cv ci vt cv cmul co caddc co cF cfv citg cmin
      co cmul co caddc co cabs cfv cT vr cv c2 cexp co cmul co cle wbr wi vr
      crp wral vy cr wral vz cv cre cfv vx cv vx cv vr cv caddc co cicc co
      wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab
      cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv
      cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr cv
      vd cv c2 cdiv co clt wbr w3a vt vx cv vx cv vr cv caddc co cicc co vt cv
      ci vy cv cmul co caddc co cF cfv citg vt vx cv vx cv vr cv caddc co cicc
      co vt cv ci vy cv vr cv caddc co cmul co caddc co cF cfv citg cmin co ci
      vt vy cv vy cv vr cv caddc co cicc co vx cv vr cv caddc co ci vt cv cmul
      co caddc co cF cfv citg vt vy cv vy cv vr cv caddc co cicc co vx cv ci
      vt cv cmul co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT
      vr cv c2 cexp co cmul co cle wbr wi vr crp wral vy cr wral vx cr ve cv
      vd cv c2 cdiv co wceq vz cv cre cfv vx cv vx cv vr cv caddc co cicc co
      wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab
      cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv
      cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz cc crab wcel vr cv
      ve cv clt wbr w3a vt vx cv vx cv vr cv caddc co cicc co vt cv ci vy cv
      cmul co caddc co cF cfv citg vt vx cv vx cv vr cv caddc co cicc co vt cv
      ci vy cv vr cv caddc co cmul co caddc co cF cfv citg cmin co ci vt vy cv
      vy cv vr cv caddc co cicc co vx cv vr cv caddc co ci vt cv cmul co caddc
      co cF cfv citg vt vy cv vy cv vr cv caddc co cicc co vx cv ci vt cv cmul
      co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT vr cv c2
      cexp co cmul co cle wbr wi vr crp wral vz cv cre cfv vx cv vx cv vr cv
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
      wral vy cr ve cv vd cv c2 cdiv co wceq vz cv cre cfv vx cv vx cv vr cv
      caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co
      wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co
      cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz
      cc crab wcel vr cv ve cv clt wbr w3a vt vx cv vx cv vr cv caddc co cicc
      co vt cv ci vy cv cmul co caddc co cF cfv citg vt vx cv vx cv vr cv
      caddc co cicc co vt cv ci vy cv vr cv caddc co cmul co caddc co cF cfv
      citg cmin co ci vt vy cv vy cv vr cv caddc co cicc co vx cv vr cv caddc
      co ci vt cv cmul co caddc co cF cfv citg vt vy cv vy cv vr cv caddc co
      cicc co vx cv ci vt cv cmul co caddc co cF cfv citg cmin co cmul co
      caddc co cabs cfv cT vr cv c2 cexp co cmul co cle wbr wi vz cv cre cfv
      vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv
      caddc co cicc co wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx cv
      vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co
      cicc co wcel wa vz cc crab wcel vr cv vd cv c2 cdiv co clt wbr w3a vt vx
      cv vx cv vr cv caddc co cicc co vt cv ci vy cv cmul co caddc co cF cfv
      citg vt vx cv vx cv vr cv caddc co cicc co vt cv ci vy cv vr cv caddc co
      cmul co caddc co cF cfv citg cmin co ci vt vy cv vy cv vr cv caddc co
      cicc co vx cv vr cv caddc co ci vt cv cmul co caddc co cF cfv citg vt vy
      cv vy cv vr cv caddc co cicc co vx cv ci vt cv cmul co caddc co cF cfv
      citg cmin co cmul co caddc co cabs cfv cT vr cv c2 cexp co cmul co cle
      wbr wi vr crp ve cv vd cv c2 cdiv co wceq vz cv cre cfv vx cv vx cv vr
      cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc
      co wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co
      cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz
      cc crab wcel vr cv ve cv clt wbr w3a vz cv cre cfv vx cv vx cv vr cv
      caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co
      wcel wa vz cc crab cA wss cP vz cv cre cfv vx cv vx cv vr cv caddc co
      cicc co wcel vz cv cim cfv vy cv vy cv vr cv caddc co cicc co wcel wa vz
      cc crab wcel vr cv vd cv c2 cdiv co clt wbr w3a vt vx cv vx cv vr cv
      caddc co cicc co vt cv ci vy cv cmul co caddc co cF cfv citg vt vx cv vx
      cv vr cv caddc co cicc co vt cv ci vy cv vr cv caddc co cmul co caddc co
      cF cfv citg cmin co ci vt vy cv vy cv vr cv caddc co cicc co vx cv vr cv
      caddc co ci vt cv cmul co caddc co cF cfv citg vt vy cv vy cv vr cv
      caddc co cicc co vx cv ci vt cv cmul co caddc co cF cfv citg cmin co
      cmul co caddc co cabs cfv cT vr cv c2 cexp co cmul co cle wbr ve cv vd
      cv c2 cdiv co wceq vr cv ve cv clt wbr vr cv vd cv c2 cdiv co clt wbr vz
      cv cre cfv vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv
      vy cv vr cv caddc co cicc co wcel wa vz cc crab cA wss cP vz cv cre cfv
      vx cv vx cv vr cv caddc co cicc co wcel vz cv cim cfv vy cv vy cv vr cv
      caddc co cicc co wcel wa vz cc crab wcel ve cv vd cv c2 cdiv co vr cv
      clt breq2 3anbi3d imbi1d ralbidv ralbidv ralbidv rspcev syl2anc
      rexlimddv $.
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
