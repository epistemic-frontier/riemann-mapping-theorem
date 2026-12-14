${
  rmrtsqbox.1 $e |- ( ph -> R e. RR+ ) $.
  rmrtsqbox.2 $e |- ( ph -> A e. CC ) $.
  rmrtsqbox.3 $e |- ( ph -> ( Re ` A ) e. ( -u R [,] R ) ) $.
  rmrtsqbox.4 $e |- ( ph -> ( Im ` A ) e. ( -u R [,] R ) ) $.
  $( A point whose two coordinates have modulus at most R has squared modulus
    at most twice the square of R. $)
  rmrtsqbox $p |- ( ph -> ( ( abs ` A ) ^ 2 ) <_ ( 2 x. ( R ^ 2 ) ) ) $=
    wph cA cabs cfv c2 cexp co cR c2 cexp co cR c2 cexp co caddc co c2 cR c2
      cexp co cmul co cle wph cA cabs cfv c2 cexp co cA cre cfv c2 cexp co cA
      cim cfv c2 cexp co caddc co cR c2 cexp co cR c2 cexp co caddc co cle wph
      cA rmrtsqbox.2 absvalsq2d wph cA cre cfv c2 cexp co cA cim cfv c2 cexp
      co cR c2 cexp co cR c2 cexp co wph cA cre cfv wph cA rmrtsqbox.2 recld
      resqcld wph cA cim cfv wph cA rmrtsqbox.2 imcld resqcld wph cR wph cR
      rmrtsqbox.1 rpred resqcld wph cR wph cR rmrtsqbox.1 rpred resqcld wph cR
      cA cre cfv rmrtsqbox.1 rmrtsqbox.3 rmrtsqle wph cR cA cim cfv
      rmrtsqbox.1 rmrtsqbox.4 rmrtsqle le2addd eqbrtrd wph cR c2 cexp co wph
      cR c2 cexp co wph cR wph cR rmrtsqbox.1 rpred resqcld recnd 2timesd
      breqtrrd $.
$}

${
  rmrtsqtwice.1 $e |- ( ph -> R e. RR+ ) $.
  rmrtsqtwice.2 $e |- ( ph -> A e. CC ) $.
  rmrtsqtwice.3 $e |- ( ph -> ( ( abs ` A ) ^ 2 ) <_ ( 2 x. ( R ^ 2 ) ) ) $.
  $( The squared bound implies the simpler linear bound twice the radius. $)
  rmrtsqtwice $p |- ( ph -> ( abs ` A ) <_ ( 2 x. R ) ) $=
    wph cA cabs cfv c2 cR cmul co cle wbr cA cabs cfv c2 cexp co c2 cR cmul co
      c2 cexp co cle wbr wph cA cabs cfv c2 cexp co c2 cR c2 cexp co cmul co
      c2 cR cmul co c2 cexp co wph cA cabs cfv wph cA rmrtsqtwice.2 abscld
      resqcld wph c2 cR c2 cexp co cmul co wph c2 cR c2 cexp co c2 crp wcel
      wph 2rp a1i wph cR cr wcel cR cc0 wne cR c2 cexp co crp wcel wph cR
      rmrtsqtwice.1 rpred wph cR rmrtsqtwice.1 rpne0d cR sqn0rp syl2anc
      rpmulcld rpred wph c2 cR cmul co wph c2 cR cmul co wph c2 cR c2 crp wcel
      wph 2rp a1i rmrtsqtwice.1 rpmulcld rpred resqcld rmrtsqtwice.3 wph c2 cR
      c2 cexp co cmul co c4 cR c2 cexp co cmul co c2 cR cmul co c2 cexp co cle
      wph c2 c4 cle wbr c2 cR c2 cexp co cmul co c4 cR c2 cexp co cmul co cle
      wbr wph c2 c4 c2 cr wcel wph 2re a1i c4 cr wcel wph 4re a1i c2 c4 clt
      wbr wph 2lt4 a1i ltled wph c2 c4 cR c2 cexp co c2 cr wcel wph 2re a1i c4
      cr wcel wph 4re a1i wph cR cr wcel cR cc0 wne cR c2 cexp co crp wcel wph
      cR rmrtsqtwice.1 rpred wph cR rmrtsqtwice.1 rpne0d cR sqn0rp syl2anc
      lemul1d mpbid wph c2 cR cmul co c2 cexp co c2 c2 cexp co cR c2 cexp co
      cmul co c4 cR c2 cexp co cmul co wph c2 cR wph 2cnd wph cR wph cR
      rmrtsqtwice.1 rpred recnd sqmuld wph c2 c2 cexp co c4 cR c2 cexp co cmul
      c2 c2 cexp co c4 wceq wph sq2 a1i oveq1d eqtrd breqtrrd letrd wph cA
      cabs cfv c2 cR cmul co wph cA rmrtsqtwice.2 abscld wph c2 cR cmul co wph
      c2 cR c2 crp wcel wph 2rp a1i rmrtsqtwice.1 rpmulcld rpred wph cA
      rmrtsqtwice.2 absge0d wph c2 cR cmul co wph c2 cR c2 crp wcel wph 2rp
      a1i rmrtsqtwice.1 rpmulcld rpge0d le2sqd mpbird $.
$}

${
  rmrtidiff.1 $e |- ( ph -> X e. RR ) $.
  rmrtidiff.2 $e |- ( ph -> R e. RR+ ) $.
  rmrtidiff.3 $e |- ( ph -> A e. ( X [,] ( X + R ) ) ) $.
  rmrtidiff.4 $e |- ( ph -> B e. ( X [,] ( X + R ) ) ) $.
  $( A difference of two points of a closed interval belongs to the symmetric
    interval of its length. $)
  rmrtidiff $p |- ( ph -> ( A - B ) e. ( -u R [,] R ) ) $=
    wph cA cB cmin co cR cneg cR cicc co wcel cA cB cmin co cr wcel cR cneg cA
      cB cmin co cle wbr cA cB cmin co cR cle wbr w3a wph cA cB cmin co cr
      wcel cR cneg cA cB cmin co cle wbr cA cB cmin co cR cle wbr wph cA cB
      wph cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr wph cA cX cX cR
      caddc co cicc co wcel cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr
      w3a rmrtidiff.3 wph cX cr wcel cX cR caddc co cr wcel cA cX cX cR caddc
      co cicc co wcel cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr w3a
      wb rmrtidiff.1 wph cX cR rmrtidiff.1 wph cR rmrtidiff.2 rpred readdcld
      cX cX cR caddc co cA elicc2 syl2anc mpbid simp1d wph cB cr wcel cX cB
      cle wbr cB cX cR caddc co cle wbr wph cB cX cX cR caddc co cicc co wcel
      cB cr wcel cX cB cle wbr cB cX cR caddc co cle wbr w3a rmrtidiff.4 wph
      cX cr wcel cX cR caddc co cr wcel cB cX cX cR caddc co cicc co wcel cB
      cr wcel cX cB cle wbr cB cX cR caddc co cle wbr w3a wb rmrtidiff.1 wph
      cX cR rmrtidiff.1 wph cR rmrtidiff.2 rpred readdcld cX cX cR caddc co cB
      elicc2 syl2anc mpbid simp1d resubcld wph cA cB cmin co cR wph cA cB wph
      cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr wph cA cX cX cR caddc
      co cicc co wcel cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr w3a
      rmrtidiff.3 wph cX cr wcel cX cR caddc co cr wcel cA cX cX cR caddc co
      cicc co wcel cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr w3a wb
      rmrtidiff.1 wph cX cR rmrtidiff.1 wph cR rmrtidiff.2 rpred readdcld cX
      cX cR caddc co cA elicc2 syl2anc mpbid simp1d wph cB cr wcel cX cB cle
      wbr cB cX cR caddc co cle wbr wph cB cX cX cR caddc co cicc co wcel cB
      cr wcel cX cB cle wbr cB cX cR caddc co cle wbr w3a rmrtidiff.4 wph cX
      cr wcel cX cR caddc co cr wcel cB cX cX cR caddc co cicc co wcel cB cr
      wcel cX cB cle wbr cB cX cR caddc co cle wbr w3a wb rmrtidiff.1 wph cX
      cR rmrtidiff.1 wph cR rmrtidiff.2 rpred readdcld cX cX cR caddc co cB
      elicc2 syl2anc mpbid simp1d resubcld wph cR rmrtidiff.2 rpred wph cA cB
      cmin co cneg cB cA cmin co cR cle wph cA cB wph cA wph cA cr wcel cX cA
      cle wbr cA cX cR caddc co cle wbr wph cA cX cX cR caddc co cicc co wcel
      cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr w3a rmrtidiff.3 wph
      cX cr wcel cX cR caddc co cr wcel cA cX cX cR caddc co cicc co wcel cA
      cr wcel cX cA cle wbr cA cX cR caddc co cle wbr w3a wb rmrtidiff.1 wph
      cX cR rmrtidiff.1 wph cR rmrtidiff.2 rpred readdcld cX cX cR caddc co cA
      elicc2 syl2anc mpbid simp1d recnd wph cB wph cB cr wcel cX cB cle wbr cB
      cX cR caddc co cle wbr wph cB cX cX cR caddc co cicc co wcel cB cr wcel
      cX cB cle wbr cB cX cR caddc co cle wbr w3a rmrtidiff.4 wph cX cr wcel
      cX cR caddc co cr wcel cB cX cX cR caddc co cicc co wcel cB cr wcel cX
      cB cle wbr cB cX cR caddc co cle wbr w3a wb rmrtidiff.1 wph cX cR
      rmrtidiff.1 wph cR rmrtidiff.2 rpred readdcld cX cX cR caddc co cB
      elicc2 syl2anc mpbid simp1d recnd negsubdi2d wph cB cA cmin co cR cle
      wbr cB cA cR caddc co cle wbr wph cB cX cR caddc co cA cR caddc co wph
      cB cr wcel cX cB cle wbr cB cX cR caddc co cle wbr wph cB cX cX cR caddc
      co cicc co wcel cB cr wcel cX cB cle wbr cB cX cR caddc co cle wbr w3a
      rmrtidiff.4 wph cX cr wcel cX cR caddc co cr wcel cB cX cX cR caddc co
      cicc co wcel cB cr wcel cX cB cle wbr cB cX cR caddc co cle wbr w3a wb
      rmrtidiff.1 wph cX cR rmrtidiff.1 wph cR rmrtidiff.2 rpred readdcld cX
      cX cR caddc co cB elicc2 syl2anc mpbid simp1d wph cX cR rmrtidiff.1 wph
      cR rmrtidiff.2 rpred readdcld wph cA cR wph cA cr wcel cX cA cle wbr cA
      cX cR caddc co cle wbr wph cA cX cX cR caddc co cicc co wcel cA cr wcel
      cX cA cle wbr cA cX cR caddc co cle wbr w3a rmrtidiff.3 wph cX cr wcel
      cX cR caddc co cr wcel cA cX cX cR caddc co cicc co wcel cA cr wcel cX
      cA cle wbr cA cX cR caddc co cle wbr w3a wb rmrtidiff.1 wph cX cR
      rmrtidiff.1 wph cR rmrtidiff.2 rpred readdcld cX cX cR caddc co cA
      elicc2 syl2anc mpbid simp1d wph cR rmrtidiff.2 rpred readdcld wph cB cr
      wcel cX cB cle wbr cB cX cR caddc co cle wbr wph cB cX cX cR caddc co
      cicc co wcel cB cr wcel cX cB cle wbr cB cX cR caddc co cle wbr w3a
      rmrtidiff.4 wph cX cr wcel cX cR caddc co cr wcel cB cX cX cR caddc co
      cicc co wcel cB cr wcel cX cB cle wbr cB cX cR caddc co cle wbr w3a wb
      rmrtidiff.1 wph cX cR rmrtidiff.1 wph cR rmrtidiff.2 rpred readdcld cX
      cX cR caddc co cB elicc2 syl2anc mpbid simp3d wph cX cA cR rmrtidiff.1
      wph cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr wph cA cX cX cR
      caddc co cicc co wcel cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr
      w3a rmrtidiff.3 wph cX cr wcel cX cR caddc co cr wcel cA cX cX cR caddc
      co cicc co wcel cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr w3a
      wb rmrtidiff.1 wph cX cR rmrtidiff.1 wph cR rmrtidiff.2 rpred readdcld
      cX cX cR caddc co cA elicc2 syl2anc mpbid simp1d wph cR rmrtidiff.2
      rpred wph cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr wph cA cX
      cX cR caddc co cicc co wcel cA cr wcel cX cA cle wbr cA cX cR caddc co
      cle wbr w3a rmrtidiff.3 wph cX cr wcel cX cR caddc co cr wcel cA cX cX
      cR caddc co cicc co wcel cA cr wcel cX cA cle wbr cA cX cR caddc co cle
      wbr w3a wb rmrtidiff.1 wph cX cR rmrtidiff.1 wph cR rmrtidiff.2 rpred
      readdcld cX cX cR caddc co cA elicc2 syl2anc mpbid simp2d leadd1dd letrd
      wph cB cA cR wph cB cr wcel cX cB cle wbr cB cX cR caddc co cle wbr wph
      cB cX cX cR caddc co cicc co wcel cB cr wcel cX cB cle wbr cB cX cR
      caddc co cle wbr w3a rmrtidiff.4 wph cX cr wcel cX cR caddc co cr wcel
      cB cX cX cR caddc co cicc co wcel cB cr wcel cX cB cle wbr cB cX cR
      caddc co cle wbr w3a wb rmrtidiff.1 wph cX cR rmrtidiff.1 wph cR
      rmrtidiff.2 rpred readdcld cX cX cR caddc co cB elicc2 syl2anc mpbid
      simp1d wph cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr wph cA cX
      cX cR caddc co cicc co wcel cA cr wcel cX cA cle wbr cA cX cR caddc co
      cle wbr w3a rmrtidiff.3 wph cX cr wcel cX cR caddc co cr wcel cA cX cX
      cR caddc co cicc co wcel cA cr wcel cX cA cle wbr cA cX cR caddc co cle
      wbr w3a wb rmrtidiff.1 wph cX cR rmrtidiff.1 wph cR rmrtidiff.2 rpred
      readdcld cX cX cR caddc co cA elicc2 syl2anc mpbid simp1d wph cR
      rmrtidiff.2 rpred lesubadd2d mpbird eqbrtrd lenegcon1d wph cA cB cmin co
      cR cle wbr cA cB cR caddc co cle wbr wph cA cX cR caddc co cB cR caddc
      co wph cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr wph cA cX cX
      cR caddc co cicc co wcel cA cr wcel cX cA cle wbr cA cX cR caddc co cle
      wbr w3a rmrtidiff.3 wph cX cr wcel cX cR caddc co cr wcel cA cX cX cR
      caddc co cicc co wcel cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr
      w3a wb rmrtidiff.1 wph cX cR rmrtidiff.1 wph cR rmrtidiff.2 rpred
      readdcld cX cX cR caddc co cA elicc2 syl2anc mpbid simp1d wph cX cR
      rmrtidiff.1 wph cR rmrtidiff.2 rpred readdcld wph cB cR wph cB cr wcel
      cX cB cle wbr cB cX cR caddc co cle wbr wph cB cX cX cR caddc co cicc co
      wcel cB cr wcel cX cB cle wbr cB cX cR caddc co cle wbr w3a rmrtidiff.4
      wph cX cr wcel cX cR caddc co cr wcel cB cX cX cR caddc co cicc co wcel
      cB cr wcel cX cB cle wbr cB cX cR caddc co cle wbr w3a wb rmrtidiff.1
      wph cX cR rmrtidiff.1 wph cR rmrtidiff.2 rpred readdcld cX cX cR caddc
      co cB elicc2 syl2anc mpbid simp1d wph cR rmrtidiff.2 rpred readdcld wph
      cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr wph cA cX cX cR caddc
      co cicc co wcel cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr w3a
      rmrtidiff.3 wph cX cr wcel cX cR caddc co cr wcel cA cX cX cR caddc co
      cicc co wcel cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr w3a wb
      rmrtidiff.1 wph cX cR rmrtidiff.1 wph cR rmrtidiff.2 rpred readdcld cX
      cX cR caddc co cA elicc2 syl2anc mpbid simp3d wph cX cB cR rmrtidiff.1
      wph cB cr wcel cX cB cle wbr cB cX cR caddc co cle wbr wph cB cX cX cR
      caddc co cicc co wcel cB cr wcel cX cB cle wbr cB cX cR caddc co cle wbr
      w3a rmrtidiff.4 wph cX cr wcel cX cR caddc co cr wcel cB cX cX cR caddc
      co cicc co wcel cB cr wcel cX cB cle wbr cB cX cR caddc co cle wbr w3a
      wb rmrtidiff.1 wph cX cR rmrtidiff.1 wph cR rmrtidiff.2 rpred readdcld
      cX cX cR caddc co cB elicc2 syl2anc mpbid simp1d wph cR rmrtidiff.2
      rpred wph cB cr wcel cX cB cle wbr cB cX cR caddc co cle wbr wph cB cX
      cX cR caddc co cicc co wcel cB cr wcel cX cB cle wbr cB cX cR caddc co
      cle wbr w3a rmrtidiff.4 wph cX cr wcel cX cR caddc co cr wcel cB cX cX
      cR caddc co cicc co wcel cB cr wcel cX cB cle wbr cB cX cR caddc co cle
      wbr w3a wb rmrtidiff.1 wph cX cR rmrtidiff.1 wph cR rmrtidiff.2 rpred
      readdcld cX cX cR caddc co cB elicc2 syl2anc mpbid simp2d leadd1dd letrd
      wph cA cB cR wph cA cr wcel cX cA cle wbr cA cX cR caddc co cle wbr wph
      cA cX cX cR caddc co cicc co wcel cA cr wcel cX cA cle wbr cA cX cR
      caddc co cle wbr w3a rmrtidiff.3 wph cX cr wcel cX cR caddc co cr wcel
      cA cX cX cR caddc co cicc co wcel cA cr wcel cX cA cle wbr cA cX cR
      caddc co cle wbr w3a wb rmrtidiff.1 wph cX cR rmrtidiff.1 wph cR
      rmrtidiff.2 rpred readdcld cX cX cR caddc co cA elicc2 syl2anc mpbid
      simp1d wph cB cr wcel cX cB cle wbr cB cX cR caddc co cle wbr wph cB cX
      cX cR caddc co cicc co wcel cB cr wcel cX cB cle wbr cB cX cR caddc co
      cle wbr w3a rmrtidiff.4 wph cX cr wcel cX cR caddc co cr wcel cB cX cX
      cR caddc co cicc co wcel cB cr wcel cX cB cle wbr cB cX cR caddc co cle
      wbr w3a wb rmrtidiff.1 wph cX cR rmrtidiff.1 wph cR rmrtidiff.2 rpred
      readdcld cX cX cR caddc co cB elicc2 syl2anc mpbid simp1d wph cR
      rmrtidiff.2 rpred lesubadd2d mpbird 3jca wph cR cneg cr wcel cR cr wcel
      cA cB cmin co cR cneg cR cicc co wcel cA cB cmin co cr wcel cR cneg cA
      cB cmin co cle wbr cA cB cmin co cR cle wbr w3a wb wph cR wph cR
      rmrtidiff.2 rpred renegcld wph cR rmrtidiff.2 rpred cR cneg cR cA cB
      cmin co elicc2 syl2anc mpbird $.
$}

${
  $d z A $.
  $d z B $.
  $d z X $.
  $d z Y $.
  $d z R $.
  rmrtsqdiam.1 $e |- ( ph -> X e. RR ) $.
  rmrtsqdiam.2 $e |- ( ph -> Y e. RR ) $.
  rmrtsqdiam.3 $e |- ( ph -> R e. RR+ ) $.
  rmrtsqdiam.4 $e |- ( ph -> A e. { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R
    ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } ) $.
  rmrtsqdiam.5 $e |- ( ph -> B e. { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R
    ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } ) $.
  $( The distance between two points of a square is bounded by twice its side
    length. $)
  rmrtsqdiam $p |- ( ph -> ( abs ` ( A - B ) ) <_ ( 2 x. R ) ) $=
    wph cA cB cmin co cR rmrtsqdiam.3 wph cA cB wph cA cc wcel cA cre cfv cX
      cX cR caddc co cicc co wcel cA cim cfv cY cY cR caddc co cicc co wcel wa
      wph cA vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY
      cR caddc co cicc co wcel wa vz cc crab wcel cA cc wcel cA cre cfv cX cX
      cR caddc co cicc co wcel cA cim cfv cY cY cR caddc co cicc co wcel wa wa
      rmrtsqdiam.4 vz cA cR cX cY rmrtsqel sylib simpld wph cB cc wcel cB cre
      cfv cX cX cR caddc co cicc co wcel cB cim cfv cY cY cR caddc co cicc co
      wcel wa wph cB vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel cB cc wcel cB cre
      cfv cX cX cR caddc co cicc co wcel cB cim cfv cY cY cR caddc co cicc co
      wcel wa wa rmrtsqdiam.5 vz cB cR cX cY rmrtsqel sylib simpld subcld wph
      cA cB cmin co cR rmrtsqdiam.3 wph cA cB wph cA cc wcel cA cre cfv cX cX
      cR caddc co cicc co wcel cA cim cfv cY cY cR caddc co cicc co wcel wa
      wph cA vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY
      cR caddc co cicc co wcel wa vz cc crab wcel cA cc wcel cA cre cfv cX cX
      cR caddc co cicc co wcel cA cim cfv cY cY cR caddc co cicc co wcel wa wa
      rmrtsqdiam.4 vz cA cR cX cY rmrtsqel sylib simpld wph cB cc wcel cB cre
      cfv cX cX cR caddc co cicc co wcel cB cim cfv cY cY cR caddc co cicc co
      wcel wa wph cB vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel cB cc wcel cB cre
      cfv cX cX cR caddc co cicc co wcel cB cim cfv cY cY cR caddc co cicc co
      wcel wa wa rmrtsqdiam.5 vz cB cR cX cY rmrtsqel sylib simpld subcld wph
      cA cB cmin co cre cfv cA cre cfv cB cre cfv cmin co cR cneg cR cicc co
      wph cA cB wph cA cc wcel cA cre cfv cX cX cR caddc co cicc co wcel cA
      cim cfv cY cY cR caddc co cicc co wcel wa wph cA vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab wcel cA cc wcel cA cre cfv cX cX cR caddc co cicc co wcel cA cim
      cfv cY cY cR caddc co cicc co wcel wa wa rmrtsqdiam.4 vz cA cR cX cY
      rmrtsqel sylib simpld wph cB cc wcel cB cre cfv cX cX cR caddc co cicc
      co wcel cB cim cfv cY cY cR caddc co cicc co wcel wa wph cB vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab wcel cB cc wcel cB cre cfv cX cX cR caddc co cicc
      co wcel cB cim cfv cY cY cR caddc co cicc co wcel wa wa rmrtsqdiam.5 vz
      cB cR cX cY rmrtsqel sylib simpld resubd wph cA cre cfv cB cre cfv cR cX
      rmrtsqdiam.1 rmrtsqdiam.3 wph cA cc wcel cA cre cfv cX cX cR caddc co
      cicc co wcel cA cim cfv cY cY cR caddc co cicc co wcel wph cA vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab wcel cA cc wcel cA cre cfv cX cX cR caddc co cicc
      co wcel cA cim cfv cY cY cR caddc co cicc co wcel wa wa rmrtsqdiam.4 vz
      cA cR cX cY rmrtsqel sylib simprld wph cB cc wcel cB cre cfv cX cX cR
      caddc co cicc co wcel cB cim cfv cY cY cR caddc co cicc co wcel wph cB
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel cB cc wcel cB cre cfv cX cX cR
      caddc co cicc co wcel cB cim cfv cY cY cR caddc co cicc co wcel wa wa
      rmrtsqdiam.5 vz cB cR cX cY rmrtsqel sylib simprld rmrtidiff eqeltrd wph
      cA cB cmin co cim cfv cA cim cfv cB cim cfv cmin co cR cneg cR cicc co
      wph cA cB wph cA cc wcel cA cre cfv cX cX cR caddc co cicc co wcel cA
      cim cfv cY cY cR caddc co cicc co wcel wa wph cA vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab wcel cA cc wcel cA cre cfv cX cX cR caddc co cicc co wcel cA cim
      cfv cY cY cR caddc co cicc co wcel wa wa rmrtsqdiam.4 vz cA cR cX cY
      rmrtsqel sylib simpld wph cB cc wcel cB cre cfv cX cX cR caddc co cicc
      co wcel cB cim cfv cY cY cR caddc co cicc co wcel wa wph cB vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab wcel cB cc wcel cB cre cfv cX cX cR caddc co cicc
      co wcel cB cim cfv cY cY cR caddc co cicc co wcel wa wa rmrtsqdiam.5 vz
      cB cR cX cY rmrtsqel sylib simpld imsubd wph cA cim cfv cB cim cfv cR cY
      rmrtsqdiam.2 rmrtsqdiam.3 wph cA cc wcel cA cre cfv cX cX cR caddc co
      cicc co wcel cA cim cfv cY cY cR caddc co cicc co wcel wph cA vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab wcel cA cc wcel cA cre cfv cX cX cR caddc co cicc
      co wcel cA cim cfv cY cY cR caddc co cicc co wcel wa wa rmrtsqdiam.4 vz
      cA cR cX cY rmrtsqel sylib simprrd wph cB cc wcel cB cre cfv cX cX cR
      caddc co cicc co wcel cB cim cfv cY cY cR caddc co cicc co wcel wph cB
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel cB cc wcel cB cre cfv cX cX cR
      caddc co cicc co wcel cB cim cfv cY cY cR caddc co cicc co wcel wa wa
      rmrtsqdiam.5 vz cB cR cX cY rmrtsqel sylib simprrd rmrtidiff eqeltrd
      rmrtsqbox rmrtsqtwice $.
$}
