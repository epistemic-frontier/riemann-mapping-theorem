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
  rmangnear.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmangnear.2 $e |- ( ph -> F : A --> CC ) $.
  rmangnear.3 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmangnear.4 $e |- ( ph -> P e. A ) $.
  rmangnear.5 $e |- ( ph -> T e. RR+ ) $.
  rmangnear.6 $e |- ( ph -> X e. RR ) $.
  rmangnear.7 $e |- ( ph -> Y e. RR ) $.
  rmangnear.8 $e |- ( ph -> R e. RR+ ) $.
  rmangnear.9 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) ) /\
    ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } C_ A ) $.
  rmangnear.10 $e |- ( ph -> P e. { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R
    ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } ) $.
  rmangnear.11 $e |- ( ph -> R < ( D / 2 ) ) $.
  rmangnear.12 $e |- ( ph -> D e. RR+ ) $.
  rmangnear.13 $e |- ( ph -> A. u e. ( A \ { P } ) ( ( u =/= P /\ ( abs ` ( u
    - P ) ) < D ) -> ( abs ` ( ( ( w e. ( A \ { P } ) |-> ( ( ( F ` w ) - ( F
    ` P ) ) / ( w - P ) ) ) ` u ) - ( ( CC _D F ) ` P ) ) ) < ( ( T / 4 ) / 2
    ) ) ) $.
  $( On a small square containing the base point, the affine approximation has
    error bounded by one quarter of the tolerance times the side. $)
  rmangnear $p |- ( ( ph /\ j e. { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R )
    ) /\ ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } ) -> ( abs ` ( ( F ` j ) - ( (
    F ` P ) + ( ( ( CC _D F ) ` P ) x. ( j - P ) ) ) ) ) <_ ( ( T / 4 ) x. R )
    ) $=
    wph vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY
      cR caddc co cicc co wcel wa vz cc crab wcel wa vw vu cA cD cP cR cT cF
      vj cv wph cA ccnfld ctopn cfv wcel vj cv vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      wcel rmangnear.1 adantr wph cA cc cF wf vj cv vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab wcel rmangnear.2 adantr wph cA cc cF cdv co cdm wss vj cv vz cv
      cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co
      cicc co wcel wa vz cc crab wcel rmangnear.3 adantr wph cP cA wcel vj cv
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel rmangnear.4 adantr wph cT crp
      wcel vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY
      cY cR caddc co cicc co wcel wa vz cc crab wcel rmangnear.5 adantr wph cR
      crp wcel vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel rmangnear.8 adantr
      wph cD crp wcel vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv
      cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel rmangnear.12
      adantr wph vu cv cP wne vu cv cP cmin co cabs cfv cD clt wbr wa vu cv vw
      cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co
      cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co
      clt wbr wi vu cA cP csn cdif wral vj cv vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      wcel rmangnear.13 adantr wph vz cv cre cfv cX cX cR caddc co cicc co
      wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA vj cv
      rmangnear.9 sselda wph vj cv vz cv cre cfv cX cX cR caddc co cicc co
      wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel wa
      vz vj cv cP cR cX cY wph cX cr wcel vj cv vz cv cre cfv cX cX cR caddc
      co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc
      crab wcel rmangnear.6 adantr wph cY cr wcel vj cv vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab wcel rmangnear.7 adantr wph cR crp wcel vj cv vz cv cre cfv cX
      cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel
      wa vz cc crab wcel rmangnear.8 adantr wph vj cv vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab wcel simpr wph cP vz cv cre cfv cX cX cR caddc co cicc co wcel
      vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel vj cv vz
      cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc
      co cicc co wcel wa vz cc crab wcel rmangnear.10 adantr rmrtsqdiam wph cR
      cD c2 cdiv co clt wbr vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel
      vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel
      rmangnear.11 adantr rmangerrall $.
$}
