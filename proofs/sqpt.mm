${
  rmrtpoint.1 $e |- ( ph -> U e. RR ) $.
  rmrtpoint.2 $e |- ( ph -> V e. RR ) $.
  $( A pair of real coordinates determines a complex number. $)
  rmrtpoint $p |- ( ph -> ( U + ( _i x. V ) ) e. CC ) $=
    wph cU ci cV cmul co wph cU rmrtpoint.1 recnd wph ci cV ci cc wcel wph
      ax-icn a1i wph cV rmrtpoint.2 recnd mulcld addcld $.
$}

${
  $d z X $.
  $d z Y $.
  $d z R $.
  $d z A $.
  $( Coordinate criterion for membership in a closed square. $)
  rmrtsqel $p |- ( A e. { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) ) /\ (
    Im ` z ) e. ( Y [,] ( Y + R ) ) ) } <-> ( A e. CC /\ ( ( Re ` A ) e. ( X
    [,] ( X + R ) ) /\ ( Im ` A ) e. ( Y [,] ( Y + R ) ) ) ) ) $=
    vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc
      co cicc co wcel wa cA cre cfv cX cX cR caddc co cicc co wcel cA cim cfv
      cY cY cR caddc co cicc co wcel wa vz cA cc vz cv cA wceq vz cv cre cfv
      cX cX cR caddc co cicc co wcel cA cre cfv cX cX cR caddc co cicc co wcel
      vz cv cim cfv cY cY cR caddc co cicc co wcel cA cim cfv cY cY cR caddc
      co cicc co wcel vz cv cA wceq vz cv cre cfv cA cre cfv cX cX cR caddc co
      cicc co vz cv cA cre fveq2 eleq1d vz cv cA wceq vz cv cim cfv cA cim cfv
      cY cY cR caddc co cicc co vz cv cA cim fveq2 eleq1d anbi12d elrab $.
$}
${
  rmut039.1 $e |- ( ph -> A e. RR ) $.
  rmut039.2 $e |- ( ph -> B e. RR+ ) $.
  $( Shared derivation using readdcld, rpred. $)
  rmut039 $p |- ( ph -> ( A + B ) e. RR ) $=
    wph cA cB rmut039.1 wph cB rmut039.2 rpred readdcld $.
$}


${
  $d z X $.
  $d z Y $.
  $d z R $.
  $d z U $.
  $d z V $.
  rmrtsqpt.1 $e |- ( ph -> X e. RR ) $.
  rmrtsqpt.2 $e |- ( ph -> Y e. RR ) $.
  rmrtsqpt.3 $e |- ( ph -> R e. RR+ ) $.
  rmrtsqpt.4 $e |- ( ph -> U e. ( X [,] ( X + R ) ) ) $.
  rmrtsqpt.5 $e |- ( ph -> V e. ( Y [,] ( Y + R ) ) ) $.
  $( Cartesian points with both coordinates in the defining intervals belong
    to the square. $)
  rmrtsqpt $p |- ( ph -> ( U + ( _i x. V ) ) e. { z e. CC | ( ( Re ` z ) e. (
    X [,] ( X + R ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } ) $=
    wph vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa cU ci cV cmul co caddc co cre cfv cX cX cR
      caddc co cicc co wcel cU ci cV cmul co caddc co cim cfv cY cY cR caddc
      co cicc co wcel wa vz cU ci cV cmul co caddc co cc vz cv cU ci cV cmul
      co caddc co wceq vz cv cre cfv cX cX cR caddc co cicc co wcel cU ci cV
      cmul co caddc co cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY
      cY cR caddc co cicc co wcel cU ci cV cmul co caddc co cim cfv cY cY cR
      caddc co cicc co wcel vz cv cU ci cV cmul co caddc co wceq vz cv cre cfv
      cU ci cV cmul co caddc co cre cfv cX cX cR caddc co cicc co vz cv cU ci
      cV cmul co caddc co cre fveq2 eleq1d vz cv cU ci cV cmul co caddc co
      wceq vz cv cim cfv cU ci cV cmul co caddc co cim cfv cY cY cR caddc co
      cicc co vz cv cU ci cV cmul co caddc co cim fveq2 eleq1d anbi12d wph cU
      cV wph cX cr wcel cX cR caddc co cr wcel cU cX cX cR caddc co cicc co
      wcel cU cr wcel rmrtsqpt.1 wph cX cR rmrtsqpt.1 rmrtsqpt.3 rmut039
      rmrtsqpt.4 cX cX cR caddc co cU eliccre syl3anc wph cY cr wcel cY cR
      caddc co cr wcel cV cY cY cR caddc co cicc co wcel cV cr wcel rmrtsqpt.2
      wph cY cR rmrtsqpt.2 rmrtsqpt.3 rmut039 rmrtsqpt.5 cY cY cR caddc co cV
      eliccre syl3anc rmrtpoint wph cU ci cV cmul co caddc co cre cfv cX cX cR
      caddc co cicc co wcel cU ci cV cmul co caddc co cim cfv cY cY cR caddc
      co cicc co wcel wph cU ci cV cmul co caddc co cre cfv cU cX cX cR caddc
      co cicc co wph cU cV wph cX cr wcel cX cR caddc co cr wcel cU cX cX cR
      caddc co cicc co wcel cU cr wcel rmrtsqpt.1 wph cX cR rmrtsqpt.1
      rmrtsqpt.3 rmut039 rmrtsqpt.4 cX cX cR caddc co cU eliccre syl3anc wph
      cY cr wcel cY cR caddc co cr wcel cV cY cY cR caddc co cicc co wcel cV
      cr wcel rmrtsqpt.2 wph cY cR rmrtsqpt.2 rmrtsqpt.3 rmut039 rmrtsqpt.5 cY
      cY cR caddc co cV eliccre syl3anc crred rmrtsqpt.4 eqeltrd wph cU ci cV
      cmul co caddc co cim cfv cV cY cY cR caddc co cicc co wph cU cV wph cX
      cr wcel cX cR caddc co cr wcel cU cX cX cR caddc co cicc co wcel cU cr
      wcel rmrtsqpt.1 wph cX cR rmrtsqpt.1 rmrtsqpt.3 rmut039 rmrtsqpt.4 cX cX
      cR caddc co cU eliccre syl3anc wph cY cr wcel cY cR caddc co cr wcel cV
      cY cY cR caddc co cicc co wcel cV cr wcel rmrtsqpt.2 wph cY cR
      rmrtsqpt.2 rmrtsqpt.3 rmut039 rmrtsqpt.5 cY cY cR caddc co cV eliccre
      syl3anc crimd rmrtsqpt.5 eqeltrd jca elrabd $.
$}

${
  rmrtsqle.1 $e |- ( ph -> R e. RR+ ) $.
  rmrtsqle.2 $e |- ( ph -> T e. ( -u R [,] R ) ) $.
  $( Every real coordinate in the symmetric interval has square at most the
    squared radius. $)
  rmrtsqle $p |- ( ph -> ( T ^ 2 ) <_ ( R ^ 2 ) ) $=
    wph cT cabs cfv c2 cexp co cT c2 cexp co cR c2 cexp co cle wph cT cr wcel
      cT cabs cfv c2 cexp co cT c2 cexp co wceq wph cT cr wcel cR cneg cT cle
      wbr cT cR cle wbr wph cT cR cneg cR cicc co wcel cT cr wcel cR cneg cT
      cle wbr cT cR cle wbr w3a rmrtsqle.2 wph cR cneg cr wcel cR cr wcel cT
      cR cneg cR cicc co wcel cT cr wcel cR cneg cT cle wbr cT cR cle wbr w3a
      wb wph cR wph cR rmrtsqle.1 rpred renegcld wph cR rmrtsqle.1 rpred cR
      cneg cR cT elicc2 syl2anc mpbid simp1d cT absresq syl wph cT cabs cfv cR
      cle wbr cT cabs cfv c2 cexp co cR c2 cexp co cle wbr wph cT cabs cfv cR
      cle wbr cR cneg cT cle wbr cT cR cle wbr wa wph cR cneg cT cle wbr cT cR
      cle wbr wph cT cr wcel cR cneg cT cle wbr cT cR cle wbr wph cT cR cneg
      cR cicc co wcel cT cr wcel cR cneg cT cle wbr cT cR cle wbr w3a
      rmrtsqle.2 wph cR cneg cr wcel cR cr wcel cT cR cneg cR cicc co wcel cT
      cr wcel cR cneg cT cle wbr cT cR cle wbr w3a wb wph cR wph cR rmrtsqle.1
      rpred renegcld wph cR rmrtsqle.1 rpred cR cneg cR cT elicc2 syl2anc
      mpbid simp2d wph cT cr wcel cR cneg cT cle wbr cT cR cle wbr wph cT cR
      cneg cR cicc co wcel cT cr wcel cR cneg cT cle wbr cT cR cle wbr w3a
      rmrtsqle.2 wph cR cneg cr wcel cR cr wcel cT cR cneg cR cicc co wcel cT
      cr wcel cR cneg cT cle wbr cT cR cle wbr w3a wb wph cR wph cR rmrtsqle.1
      rpred renegcld wph cR rmrtsqle.1 rpred cR cneg cR cT elicc2 syl2anc
      mpbid simp3d jca wph cT cR wph cT cr wcel cR cneg cT cle wbr cT cR cle
      wbr wph cT cR cneg cR cicc co wcel cT cr wcel cR cneg cT cle wbr cT cR
      cle wbr w3a rmrtsqle.2 wph cR cneg cr wcel cR cr wcel cT cR cneg cR cicc
      co wcel cT cr wcel cR cneg cT cle wbr cT cR cle wbr w3a wb wph cR wph cR
      rmrtsqle.1 rpred renegcld wph cR rmrtsqle.1 rpred cR cneg cR cT elicc2
      syl2anc mpbid simp1d wph cR rmrtsqle.1 rpred absled mpbird wph cT cabs
      cfv cR wph cT wph cT wph cT cr wcel cR cneg cT cle wbr cT cR cle wbr wph
      cT cR cneg cR cicc co wcel cT cr wcel cR cneg cT cle wbr cT cR cle wbr
      w3a rmrtsqle.2 wph cR cneg cr wcel cR cr wcel cT cR cneg cR cicc co wcel
      cT cr wcel cR cneg cT cle wbr cT cR cle wbr w3a wb wph cR wph cR
      rmrtsqle.1 rpred renegcld wph cR rmrtsqle.1 rpred cR cneg cR cT elicc2
      syl2anc mpbid simp1d recnd abscld wph cR rmrtsqle.1 rpred wph cT wph cT
      wph cT cr wcel cR cneg cT cle wbr cT cR cle wbr wph cT cR cneg cR cicc
      co wcel cT cr wcel cR cneg cT cle wbr cT cR cle wbr w3a rmrtsqle.2 wph
      cR cneg cr wcel cR cr wcel cT cR cneg cR cicc co wcel cT cr wcel cR cneg
      cT cle wbr cT cR cle wbr w3a wb wph cR wph cR rmrtsqle.1 rpred renegcld
      wph cR rmrtsqle.1 rpred cR cneg cR cT elicc2 syl2anc mpbid simp1d recnd
      absge0d wph cR rmrtsqle.1 rpge0d le2sqd mpbid eqbrtrrd $.
$}
