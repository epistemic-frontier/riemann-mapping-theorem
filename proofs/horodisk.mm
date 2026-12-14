${
  rmschvec.1 $e |- ( ph -> Z e. CC ) $.
  rmschvec.2 $e |- ( ph -> U e. CC ) $.
  rmschvec.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  $( Squared distance to a unit direction in terms of the radial and linear
    parts. $)
  rmschvec $p |- ( ph -> ( ( abs ` ( U - Z ) ) ^ 2 ) = ( 1 + ( ( ( abs ` Z ) ^
    2 ) - ( 2 x. ( Re ` ( U x. ( * ` Z ) ) ) ) ) ) ) $=
    wph cU cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co caddc co
      c2 cU cZ ccj cfv cmul co cre cfv cmul co cmin co c1 cZ cabs cfv c2 cexp
      co c2 cU cZ ccj cfv cmul co cre cfv cmul co cmin co caddc co wph cU cZ
      cmin co cabs cfv c2 cexp co cU cabs cfv c2 cexp co cZ cabs cfv c2 cexp
      co caddc co c2 cU cZ ccj cfv cmul co cre cfv cmul co cmin co c1 cZ cabs
      cfv c2 cexp co caddc co c2 cU cZ ccj cfv cmul co cre cfv cmul co cmin co
      wph cU cc wcel cZ cc wcel cU cZ cmin co cabs cfv c2 cexp co cU cabs cfv
      c2 cexp co cZ cabs cfv c2 cexp co caddc co c2 cU cZ ccj cfv cmul co cre
      cfv cmul co cmin co wceq rmschvec.2 rmschvec.1 cU cZ sqabssub syl2anc
      wph cU cabs cfv c2 cexp co cZ cabs cfv c2 cexp co caddc co c1 cZ cabs
      cfv c2 cexp co caddc co c2 cU cZ ccj cfv cmul co cre cfv cmul co cmin
      wph cU cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co caddc wph cU cabs
      cfv c2 cexp co c1 c2 cexp co c1 wph cU cabs cfv c1 c2 cexp rmschvec.3
      oveq1d sq1 eqtrdi oveq1d oveq1d eqtrd wph c1 cZ cabs cfv c2 cexp co c2
      cU cZ ccj cfv cmul co cre cfv cmul co wph 1cnd wph cZ cabs cfv c2 cexp
      co wph cZ cabs cfv wph cZ rmschvec.1 abscld resqcld recnd wph c2 cU cZ
      ccj cfv cmul co cre cfv wph 2cnd wph cU cZ ccj cfv cmul co cre cfv wph
      cU cZ ccj cfv cmul co wph cU cZ ccj cfv rmschvec.2 wph cZ rmschvec.1
      cjcld mulcld recld recnd mulcld addsubassd eqtrd $.
$}

${
  rmschlin.1 $e |- ( ph -> Z e. CC ) $.
  rmschlin.2 $e |- ( ph -> U e. CC ) $.
  rmschlin.3 $e |- ( ph -> T e. RR ) $.
  $( The cross term of the squared distance scales linearly under a real
    dilation. $)
  rmschlin $p |- ( ph -> ( 2 x. ( Re ` ( U x. ( * ` ( T x. Z ) ) ) ) ) = ( T
    x. ( 2 x. ( Re ` ( U x. ( * ` Z ) ) ) ) ) ) $=
    wph c2 cU cT cZ cmul co ccj cfv cmul co cre cfv cmul co c2 cT cU cZ ccj
      cfv cmul co cre cfv cmul co cmul co cT c2 cU cZ ccj cfv cmul co cre cfv
      cmul co cmul co wph cU cT cZ cmul co ccj cfv cmul co cre cfv cT cU cZ
      ccj cfv cmul co cre cfv cmul co c2 cmul wph cU cT cZ cmul co ccj cfv
      cmul co cre cfv cT cU cZ ccj cfv cmul co cmul co cre cfv cT cU cZ ccj
      cfv cmul co cre cfv cmul co wph cU cT cZ cmul co ccj cfv cmul co cT cU
      cZ ccj cfv cmul co cmul co cre wph cU cT cZ cmul co ccj cfv cmul co cU
      cT cZ ccj cfv cmul co cmul co cT cU cZ ccj cfv cmul co cmul co wph cT cZ
      cmul co ccj cfv cT cZ ccj cfv cmul co cU cmul wph cT cZ cmul co ccj cfv
      cT ccj cfv cZ ccj cfv cmul co cT cZ ccj cfv cmul co wph cT cZ wph cT
      rmschlin.3 recnd rmschlin.1 cjmuld wph cT ccj cfv cT cZ ccj cfv cmul wph
      cT rmschlin.3 cjred oveq1d eqtrd oveq2d wph cU cT cZ ccj cfv rmschlin.2
      wph cT rmschlin.3 recnd wph cZ rmschlin.1 cjcld mul12d eqtrd fveq2d wph
      cT cU cZ ccj cfv cmul co rmschlin.3 wph cU cZ ccj cfv rmschlin.2 wph cZ
      rmschlin.1 cjcld mulcld remul2d eqtrd oveq2d wph c2 cT cU cZ ccj cfv
      cmul co cre cfv wph 2cnd wph cT rmschlin.3 recnd wph cU cZ ccj cfv cmul
      co cre cfv wph cU cZ ccj cfv cmul co wph cU cZ ccj cfv rmschlin.2 wph cZ
      rmschlin.1 cjcld mulcld recld recnd mul12d eqtrd $.
$}

${
  rmschscale.1 $e |- ( ph -> Z e. CC ) $.
  rmschscale.2 $e |- ( ph -> U e. CC ) $.
  rmschscale.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  rmschscale.4 $e |- ( ph -> T e. RR ) $.
  $( Squared distance to a radially dilated point. $)
  rmschscale $p |- ( ph -> ( ( abs ` ( U - ( T x. Z ) ) ) ^ 2 ) = ( 1 + ( ( (
    T ^ 2 ) x. ( ( abs ` Z ) ^ 2 ) ) - ( T x. ( 2 x. ( Re ` ( U x. ( * ` Z ) )
    ) ) ) ) ) ) $=
    wph cU cT cZ cmul co cmin co cabs cfv c2 cexp co c1 cT cZ cmul co cabs cfv
      c2 cexp co c2 cU cT cZ cmul co ccj cfv cmul co cre cfv cmul co cmin co
      caddc co c1 cT c2 cexp co cZ cabs cfv c2 cexp co cmul co cT c2 cU cZ ccj
      cfv cmul co cre cfv cmul co cmul co cmin co caddc co wph cU cT cZ cmul
      co wph cT cZ wph cT rmschscale.4 recnd rmschscale.1 mulcld rmschscale.2
      rmschscale.3 rmschvec wph cT cZ cmul co cabs cfv c2 cexp co c2 cU cT cZ
      cmul co ccj cfv cmul co cre cfv cmul co cmin co cT c2 cexp co cZ cabs
      cfv c2 cexp co cmul co cT c2 cU cZ ccj cfv cmul co cre cfv cmul co cmul
      co cmin co c1 caddc wph cT cZ cmul co cabs cfv c2 cexp co cT c2 cexp co
      cZ cabs cfv c2 cexp co cmul co c2 cU cT cZ cmul co ccj cfv cmul co cre
      cfv cmul co cT c2 cU cZ ccj cfv cmul co cre cfv cmul co cmul co cmin wph
      cT cZ cmul co cabs cfv c2 cexp co cT cabs cfv c2 cexp co cZ cabs cfv c2
      cexp co cmul co cT c2 cexp co cZ cabs cfv c2 cexp co cmul co wph cT cZ
      cmul co cabs cfv c2 cexp co cT cabs cfv cZ cabs cfv cmul co c2 cexp co
      cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp co cmul co wph cT cZ cmul co
      cabs cfv cT cabs cfv cZ cabs cfv cmul co c2 cexp wph cT cZ wph cT
      rmschscale.4 recnd rmschscale.1 absmuld oveq1d wph cT cabs cfv cZ cabs
      cfv wph cT cabs cfv wph cT wph cT rmschscale.4 recnd abscld recnd wph cZ
      cabs cfv wph cZ rmschscale.1 abscld recnd sqmuld eqtrd wph cT cabs cfv
      c2 cexp co cT c2 cexp co cZ cabs cfv c2 cexp co cmul wph cT cr wcel cT
      cabs cfv c2 cexp co cT c2 cexp co wceq rmschscale.4 cT absresq syl
      oveq1d eqtrd wph cT cU cZ rmschscale.1 rmschscale.2 rmschscale.4
      rmschlin oveq12d oveq2d eqtrd $.
$}

${
  rmschsum.1 $e |- ( ph -> L e. CC ) $.
  rmschsum.2 $e |- ( ph -> B e. CC ) $.
  rmschsum.3 $e |- ( ph -> C e. CC ) $.
  $( Combine the radial square with the linear part of the distance. $)
  rmschsum $p |- ( ph -> ( ( L x. B ) + ( 1 + ( B - C ) ) ) = ( 1 + ( ( ( L +
    1 ) x. B ) - C ) ) ) $=
    wph cL cB cmul co c1 cB cC cmin co caddc co caddc co c1 cL cB cmul co cB
      cC cmin co caddc co caddc co c1 cL c1 caddc co cB cmul co cC cmin co
      caddc co wph cL cB cmul co c1 cB cC cmin co wph cL cB rmschsum.1
      rmschsum.2 mulcld wph 1cnd wph cB cC rmschsum.2 rmschsum.3 subcld add12d
      wph cL cB cmul co cB cC cmin co caddc co cL c1 caddc co cB cmul co cC
      cmin co c1 caddc wph cL cB cmul co cB cC cmin co caddc co cL cB cmul co
      cB caddc co cC cmin co cL c1 caddc co cB cmul co cC cmin co wph cL cB
      cmul co cB caddc co cC cmin co cL cB cmul co cB cC cmin co caddc co wph
      cL cB cmul co cB cC wph cL cB rmschsum.1 rmschsum.2 mulcld rmschsum.2
      rmschsum.3 addsubassd eqcomd wph cL cB cmul co cB caddc co cL c1 caddc
      co cB cmul co cC cmin wph cL c1 caddc co cB cmul co cL cB cmul co cB
      caddc co wph cL cB rmschsum.1 rmschsum.2 adddirp1d eqcomd oveq1d eqtrd
      oveq2d eqtrd $.
$}

${
  rmschdi.1 $e |- ( ph -> L e. CC ) $.
  rmschdi.2 $e |- ( ph -> V e. CC ) $.
  $( Distribute the dilation and move the level to the right. $)
  rmschdi $p |- ( ph -> ( ( L + 1 ) x. ( 1 + V ) ) = ( ( 1 + ( ( L + 1 ) x. V
    ) ) + L ) ) $=
    wph cL c1 caddc co c1 cV caddc co cmul co c1 cL caddc co cL c1 caddc co cV
      cmul co caddc co c1 cL c1 caddc co cV cmul co caddc co cL caddc co wph
      cL c1 caddc co c1 cV caddc co cmul co cL c1 caddc co c1 cmul co cL c1
      caddc co cV cmul co caddc co c1 cL caddc co cL c1 caddc co cV cmul co
      caddc co wph cL c1 caddc co c1 cV wph cL c1 rmschdi.1 wph 1cnd addcld
      wph 1cnd rmschdi.2 adddid wph cL c1 caddc co c1 cmul co c1 cL caddc co
      cL c1 caddc co cV cmul co caddc wph cL c1 caddc co c1 cmul co cL c1
      caddc co c1 cL caddc co wph cL c1 caddc co wph cL c1 rmschdi.1 wph 1cnd
      addcld mulridd wph cL c1 rmschdi.1 wph 1cnd addcomd eqtrd oveq1d eqtrd
      wph c1 cL cL c1 caddc co cV cmul co wph 1cnd rmschdi.1 wph cL c1 caddc
      co cV wph cL c1 rmschdi.1 wph 1cnd addcld rmschdi.2 mulcld add32d eqtrd
      $.
$}

${
  rmschpoly.1 $e |- ( ph -> L e. CC ) $.
  rmschpoly.2 $e |- ( ph -> B e. CC ) $.
  rmschpoly.3 $e |- ( ph -> C e. CC ) $.
  $( Polynomial identity for completing the square in the level inequality. $)
  rmschpoly $p |- ( ph -> ( ( L + 1 ) x. ( ( L x. B ) + ( 1 + ( B - C ) ) ) )
    = ( ( 1 + ( ( ( ( L + 1 ) ^ 2 ) x. B ) - ( ( L + 1 ) x. C ) ) ) + L ) ) $=
    wph cL c1 caddc co cL cB cmul co c1 cB cC cmin co caddc co caddc co cmul
      co c1 cL c1 caddc co cL c1 caddc co cB cmul co cC cmin co cmul co caddc
      co cL caddc co c1 cL c1 caddc co c2 cexp co cB cmul co cL c1 caddc co cC
      cmul co cmin co caddc co cL caddc co wph cL c1 caddc co cL cB cmul co c1
      cB cC cmin co caddc co caddc co cmul co cL c1 caddc co c1 cL c1 caddc co
      cB cmul co cC cmin co caddc co cmul co c1 cL c1 caddc co cL c1 caddc co
      cB cmul co cC cmin co cmul co caddc co cL caddc co wph cL cB cmul co c1
      cB cC cmin co caddc co caddc co c1 cL c1 caddc co cB cmul co cC cmin co
      caddc co cL c1 caddc co cmul wph cB cC cL rmschpoly.1 rmschpoly.2
      rmschpoly.3 rmschsum oveq2d wph cL cL c1 caddc co cB cmul co cC cmin co
      rmschpoly.1 wph cL c1 caddc co cB cmul co cC wph cL c1 caddc co cB wph
      cL c1 rmschpoly.1 wph 1cnd addcld rmschpoly.2 mulcld rmschpoly.3 subcld
      rmschdi eqtrd wph c1 cL c1 caddc co cL c1 caddc co cB cmul co cC cmin co
      cmul co caddc co c1 cL c1 caddc co c2 cexp co cB cmul co cL c1 caddc co
      cC cmul co cmin co caddc co cL caddc wph cL c1 caddc co cL c1 caddc co
      cB cmul co cC cmin co cmul co cL c1 caddc co c2 cexp co cB cmul co cL c1
      caddc co cC cmul co cmin co c1 caddc wph cL c1 caddc co cL c1 caddc co
      cB cmul co cC cmin co cmul co cL c1 caddc co cL c1 caddc co cB cmul co
      cmul co cL c1 caddc co cC cmul co cmin co cL c1 caddc co c2 cexp co cB
      cmul co cL c1 caddc co cC cmul co cmin co wph cL c1 caddc co cL c1 caddc
      co cB cmul co cC wph cL c1 rmschpoly.1 wph 1cnd addcld wph cL c1 caddc
      co cB wph cL c1 rmschpoly.1 wph 1cnd addcld rmschpoly.2 mulcld
      rmschpoly.3 subdid wph cL c1 caddc co cL c1 caddc co cB cmul co cmul co
      cL c1 caddc co c2 cexp co cB cmul co cL c1 caddc co cC cmul co cmin wph
      cL c1 caddc co cL c1 caddc co cB cmul co cmul co cL c1 caddc co cL c1
      caddc co cmul co cB cmul co cL c1 caddc co c2 cexp co cB cmul co wph cL
      c1 caddc co cL c1 caddc co cmul co cB cmul co cL c1 caddc co cL c1 caddc
      co cB cmul co cmul co wph cL c1 caddc co cL c1 caddc co cB wph cL c1
      rmschpoly.1 wph 1cnd addcld wph cL c1 rmschpoly.1 wph 1cnd addcld
      rmschpoly.2 mulassd eqcomd wph cL c1 caddc co cL c1 caddc co cmul co cL
      c1 caddc co c2 cexp co cB cmul wph cL c1 caddc co c2 cexp co cL c1 caddc
      co cL c1 caddc co cmul co wph cL c1 caddc co wph cL c1 rmschpoly.1 wph
      1cnd addcld sqvald eqcomd oveq1d eqtrd oveq1d eqtrd oveq2d oveq1d eqtrd
      $.
$}

${
  rmschbal.1 $e |- ( ph -> Z e. CC ) $.
  rmschbal.2 $e |- ( ph -> U e. CC ) $.
  rmschbal.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  rmschbal.4 $e |- ( ph -> L e. RR ) $.
  $( Complete the square for the inequality defining one Cayley horodisk. $)
  rmschbal $p |- ( ph -> ( ( L + 1 ) x. ( ( L x. ( ( abs ` Z ) ^ 2 ) ) + ( (
    abs ` ( U - Z ) ) ^ 2 ) ) ) = ( ( ( abs ` ( U - ( ( L + 1 ) x. Z ) ) ) ^ 2
    ) + L ) ) $=
    wph cL c1 caddc co cL cZ cabs cfv c2 cexp co cmul co cU cZ cmin co cabs
      cfv c2 cexp co caddc co cmul co c1 cL c1 caddc co c2 cexp co cZ cabs cfv
      c2 cexp co cmul co cL c1 caddc co c2 cU cZ ccj cfv cmul co cre cfv cmul
      co cmul co cmin co caddc co cL caddc co cU cL c1 caddc co cZ cmul co
      cmin co cabs cfv c2 cexp co cL caddc co wph cL c1 caddc co cL cZ cabs
      cfv c2 cexp co cmul co cU cZ cmin co cabs cfv c2 cexp co caddc co cmul
      co cL c1 caddc co cL cZ cabs cfv c2 cexp co cmul co c1 cZ cabs cfv c2
      cexp co c2 cU cZ ccj cfv cmul co cre cfv cmul co cmin co caddc co caddc
      co cmul co c1 cL c1 caddc co c2 cexp co cZ cabs cfv c2 cexp co cmul co
      cL c1 caddc co c2 cU cZ ccj cfv cmul co cre cfv cmul co cmul co cmin co
      caddc co cL caddc co wph cL cZ cabs cfv c2 cexp co cmul co cU cZ cmin co
      cabs cfv c2 cexp co caddc co cL cZ cabs cfv c2 cexp co cmul co c1 cZ
      cabs cfv c2 cexp co c2 cU cZ ccj cfv cmul co cre cfv cmul co cmin co
      caddc co caddc co cL c1 caddc co cmul wph cU cZ cmin co cabs cfv c2 cexp
      co c1 cZ cabs cfv c2 cexp co c2 cU cZ ccj cfv cmul co cre cfv cmul co
      cmin co caddc co cL cZ cabs cfv c2 cexp co cmul co caddc wph cU cZ
      rmschbal.1 rmschbal.2 rmschbal.3 rmschvec oveq2d oveq2d wph cZ cabs cfv
      c2 cexp co c2 cU cZ ccj cfv cmul co cre cfv cmul co cL wph cL rmschbal.4
      recnd wph cZ cabs cfv c2 cexp co wph cZ cabs cfv wph cZ rmschbal.1
      abscld resqcld recnd wph c2 cU cZ ccj cfv cmul co cre cfv wph 2cnd wph
      cU cZ ccj cfv cmul co cre cfv wph cU cZ ccj cfv cmul co wph cU cZ ccj
      cfv rmschbal.2 wph cZ rmschbal.1 cjcld mulcld recld recnd mulcld
      rmschpoly eqtrd wph cU cL c1 caddc co cZ cmul co cmin co cabs cfv c2
      cexp co c1 cL c1 caddc co c2 cexp co cZ cabs cfv c2 cexp co cmul co cL
      c1 caddc co c2 cU cZ ccj cfv cmul co cre cfv cmul co cmul co cmin co
      caddc co cL caddc wph cL c1 caddc co cU cZ rmschbal.1 rmschbal.2
      rmschbal.3 wph cL c1 rmschbal.4 wph 1red readdcld rmschscale oveq1d
      eqtr4d $.
$}

${
  rmschdist.1 $e |- ( ph -> Z e. CC ) $.
  rmschdist.2 $e |- ( ph -> U e. CC ) $.
  rmschdist.3 $e |- ( ph -> T e. RR+ ) $.
  $( Divide the center and radius by the same positive factor. $)
  rmschdist $p |- ( ph -> ( abs ` ( ( U / T ) - Z ) ) = ( ( abs ` ( U - ( T x.
    Z ) ) ) / T ) ) $=
    wph cU cT cdiv co cZ cmin co cabs cfv cU cT cZ cmul co cmin co cabs cfv cT
      cabs cfv cdiv co cU cT cZ cmul co cmin co cabs cfv cT cdiv co wph cU cT
      cZ cmul co cmin co cT cdiv co cabs cfv cU cT cdiv co cZ cmin co cabs cfv
      cU cT cZ cmul co cmin co cabs cfv cT cabs cfv cdiv co wph cU cT cZ cmul
      co cmin co cT cdiv co cU cT cdiv co cZ cmin co cabs wph cU cT cZ cmul co
      cmin co cT cdiv co cU cT cdiv co cT cZ cmul co cT cdiv co cmin co cU cT
      cdiv co cZ cmin co wph cU cT cZ cmul co cT rmschdist.2 wph cT cZ wph cT
      rmschdist.3 rpcnd rmschdist.1 mulcld wph cT rmschdist.3 rpcnd wph cT
      rmschdist.3 rpne0d divsubdird wph cT cZ cmul co cT cdiv co cZ cU cT cdiv
      co cmin wph cZ cT rmschdist.1 wph cT rmschdist.3 rpcnd wph cT
      rmschdist.3 rpne0d divcan3d oveq2d eqtrd fveq2d wph cU cT cZ cmul co
      cmin co cT wph cU cT cZ cmul co rmschdist.2 wph cT cZ wph cT rmschdist.3
      rpcnd rmschdist.1 mulcld subcld wph cT rmschdist.3 rpcnd wph cT
      rmschdist.3 rpne0d absdivd eqtr3d wph cT cabs cfv cT cU cT cZ cmul co
      cmin co cabs cfv cdiv wph cT wph cT rmschdist.3 rpred wph cT rmschdist.3
      rpge0d absidd oveq2d eqtrd $.
$}

${
  rmschle.1 $e |- ( ph -> Z e. CC ) $.
  rmschle.2 $e |- ( ph -> U e. CC ) $.
  rmschle.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  rmschle.4 $e |- ( ph -> L e. RR ) $.
  rmschle.5 $e |- ( ph -> 1 < L ) $.
  $( The cleared scan condition is equivalent to a squared-distance bound
    after dilation. $)
  rmschle $p |- ( ph -> ( ( ( abs ` ( U - Z ) ) ^ 2 ) <_ ( L x. ( 1 - ( ( abs
    ` Z ) ^ 2 ) ) ) <-> ( ( abs ` ( U - ( ( L + 1 ) x. Z ) ) ) ^ 2 ) <_ ( L ^
    2 ) ) ) $=
    wph cU cZ cmin co cabs cfv c2 cexp co cL c1 cZ cabs cfv c2 cexp co cmin co
      cmul co cle wbr cU cL c1 caddc co cZ cmul co cmin co cabs cfv c2 cexp co
      cL caddc co cL c2 cexp co cL caddc co cle wbr cU cL c1 caddc co cZ cmul
      co cmin co cabs cfv c2 cexp co cL c2 cexp co cle wbr wph cU cZ cmin co
      cabs cfv c2 cexp co cL c1 cZ cabs cfv c2 cexp co cmin co cmul co cle wbr
      cL c1 caddc co cL cZ cabs cfv c2 cexp co cmul co cU cZ cmin co cabs cfv
      c2 cexp co caddc co cmul co cL c1 caddc co cL cmul co cle wbr cU cL c1
      caddc co cZ cmul co cmin co cabs cfv c2 cexp co cL caddc co cL c2 cexp
      co cL caddc co cle wbr wph cU cZ cmin co cabs cfv c2 cexp co cL c1 cZ
      cabs cfv c2 cexp co cmin co cmul co cle wbr cL cZ cabs cfv c2 cexp co
      cmul co cU cZ cmin co cabs cfv c2 cexp co caddc co cL cle wbr cL c1
      caddc co cL cZ cabs cfv c2 cexp co cmul co cU cZ cmin co cabs cfv c2
      cexp co caddc co cmul co cL c1 caddc co cL cmul co cle wbr wph cU cZ
      cmin co cabs cfv c2 cexp co cL c1 cZ cabs cfv c2 cexp co cmin co cmul co
      cle wbr cU cZ cmin co cabs cfv c2 cexp co cL cL cZ cabs cfv c2 cexp co
      cmul co cmin co cle wbr cL cZ cabs cfv c2 cexp co cmul co cU cZ cmin co
      cabs cfv c2 cexp co caddc co cL cle wbr wph cL c1 cZ cabs cfv c2 cexp co
      cmin co cmul co cL cL cZ cabs cfv c2 cexp co cmul co cmin co cU cZ cmin
      co cabs cfv c2 cexp co cle wph cL c1 cZ cabs cfv c2 cexp co cmin co cmul
      co cL c1 cmul co cL cZ cabs cfv c2 cexp co cmul co cmin co cL cL cZ cabs
      cfv c2 cexp co cmul co cmin co wph cL c1 cZ cabs cfv c2 cexp co wph cL
      rmschle.4 recnd wph 1cnd wph cZ cabs cfv c2 cexp co wph cZ cabs cfv wph
      cZ rmschle.1 abscld resqcld recnd subdid wph cL c1 cmul co cL cL cZ cabs
      cfv c2 cexp co cmul co cmin wph cL wph cL rmschle.4 recnd mulridd oveq1d
      eqtrd breq2d wph cL cZ cabs cfv c2 cexp co cmul co cU cZ cmin co cabs
      cfv c2 cexp co cL wph cL cZ cabs cfv c2 cexp co rmschle.4 wph cZ cabs
      cfv wph cZ rmschle.1 abscld resqcld remulcld wph cU cZ cmin co cabs cfv
      wph cU cZ cmin co wph cU cZ rmschle.2 rmschle.1 subcld abscld resqcld
      rmschle.4 leaddsub2d bitr4d wph cL cZ cabs cfv c2 cexp co cmul co cU cZ
      cmin co cabs cfv c2 cexp co caddc co cL cL c1 caddc co wph cL cZ cabs
      cfv c2 cexp co cmul co cU cZ cmin co cabs cfv c2 cexp co wph cL cZ cabs
      cfv c2 cexp co rmschle.4 wph cZ cabs cfv wph cZ rmschle.1 abscld resqcld
      remulcld wph cU cZ cmin co cabs cfv wph cU cZ cmin co wph cU cZ
      rmschle.2 rmschle.1 subcld abscld resqcld readdcld rmschle.4 wph cL
      rmschle.4 rmschle.5 rmscladd lemul2d bitrd wph cL c1 caddc co cL cZ cabs
      cfv c2 cexp co cmul co cU cZ cmin co cabs cfv c2 cexp co caddc co cmul
      co cU cL c1 caddc co cZ cmul co cmin co cabs cfv c2 cexp co cL caddc co
      cL c1 caddc co cL cmul co cL c2 cexp co cL caddc co cle wph cU cL cZ
      rmschle.1 rmschle.2 rmschle.3 rmschle.4 rmschbal wph cL c1 caddc co cL
      cmul co cL cL cmul co cL caddc co cL c2 cexp co cL caddc co wph cL cL
      wph cL rmschle.4 recnd wph cL rmschle.4 recnd adddirp1d wph cL cL cmul
      co cL c2 cexp co cL caddc wph cL c2 cexp co cL cL cmul co wph cL wph cL
      rmschle.4 recnd sqvald eqcomd oveq1d eqtrd breq12d bitrd wph cU cL c1
      caddc co cZ cmul co cmin co cabs cfv c2 cexp co cL c2 cexp co cL wph cU
      cL c1 caddc co cZ cmul co cmin co cabs cfv wph cU cL c1 caddc co cZ cmul
      co cmin co wph cU cL c1 caddc co cZ cmul co rmschle.2 wph cL c1 caddc co
      cZ wph cL c1 caddc co wph cL rmschle.4 rmschle.5 rmscladd rpcnd
      rmschle.1 mulcld subcld abscld resqcld wph cL rmschle.4 resqcld
      rmschle.4 leadd1d bitr4d $.
$}

${
  rmschdiskle.1 $e |- ( ph -> Z e. CC ) $.
  rmschdiskle.2 $e |- ( ph -> U e. CC ) $.
  rmschdiskle.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  rmschdiskle.4 $e |- ( ph -> L e. RR ) $.
  rmschdiskle.5 $e |- ( ph -> 1 < L ) $.
  $( A Euclidean disk test for a single scan direction, valid even before
    assuming membership in the unit disk. $)
  rmschdiskle $p |- ( ph -> ( ( abs ` ( ( U / ( L + 1 ) ) - Z ) ) <_ ( L / ( L
    + 1 ) ) <-> ( ( abs ` ( U - Z ) ) ^ 2 ) <_ ( L x. ( 1 - ( ( abs ` Z ) ^ 2
    ) ) ) ) ) $=
    wph cU cL c1 caddc co cdiv co cZ cmin co cabs cfv cL cL c1 caddc co cdiv
      co cle wbr cU cL c1 caddc co cZ cmul co cmin co cabs cfv c2 cexp co cL
      c2 cexp co cle wbr cU cZ cmin co cabs cfv c2 cexp co cL c1 cZ cabs cfv
      c2 cexp co cmin co cmul co cle wbr wph cU cL c1 caddc co cdiv co cZ cmin
      co cabs cfv cL cL c1 caddc co cdiv co cle wbr cU cL c1 caddc co cZ cmul
      co cmin co cabs cfv cL cle wbr cU cL c1 caddc co cZ cmul co cmin co cabs
      cfv c2 cexp co cL c2 cexp co cle wbr wph cU cL c1 caddc co cdiv co cZ
      cmin co cabs cfv cL cL c1 caddc co cdiv co cle wbr cU cL c1 caddc co cZ
      cmul co cmin co cabs cfv cL c1 caddc co cdiv co cL cL c1 caddc co cdiv
      co cle wbr cU cL c1 caddc co cZ cmul co cmin co cabs cfv cL cle wbr wph
      cU cL c1 caddc co cdiv co cZ cmin co cabs cfv cU cL c1 caddc co cZ cmul
      co cmin co cabs cfv cL c1 caddc co cdiv co cL cL c1 caddc co cdiv co cle
      wph cL c1 caddc co cU cZ rmschdiskle.1 rmschdiskle.2 wph cL
      rmschdiskle.4 rmschdiskle.5 rmscladd rmschdist breq1d wph cU cL c1 caddc
      co cZ cmul co cmin co cabs cfv cL cL c1 caddc co wph cU cL c1 caddc co
      cZ cmul co cmin co wph cU cL c1 caddc co cZ cmul co rmschdiskle.2 wph cL
      c1 caddc co cZ wph cL c1 caddc co wph cL rmschdiskle.4 rmschdiskle.5
      rmscladd rpcnd rmschdiskle.1 mulcld subcld abscld rmschdiskle.4 wph cL
      rmschdiskle.4 rmschdiskle.5 rmscladd lediv1d bitr4d wph cU cL c1 caddc
      co cZ cmul co cmin co cabs cfv cL wph cU cL c1 caddc co cZ cmul co cmin
      co wph cU cL c1 caddc co cZ cmul co rmschdiskle.2 wph cL c1 caddc co cZ
      wph cL c1 caddc co wph cL rmschdiskle.4 rmschdiskle.5 rmscladd rpcnd
      rmschdiskle.1 mulcld subcld abscld rmschdiskle.4 wph cU cL c1 caddc co
      cZ cmul co cmin co wph cU cL c1 caddc co cZ cmul co rmschdiskle.2 wph cL
      c1 caddc co cZ wph cL c1 caddc co wph cL rmschdiskle.4 rmschdiskle.5
      rmscladd rpcnd rmschdiskle.1 mulcld subcld absge0d wph cL wph cL
      rmschdiskle.4 wph cc0 c1 cL wph 0red wph 1red rmschdiskle.4 cc0 c1 clt
      wbr wph 0lt1 a1i rmschdiskle.5 lttrd elrpd rpge0d le2sqd bitrd wph cU cL
      cZ rmschdiskle.1 rmschdiskle.2 rmschdiskle.3 rmschdiskle.4 rmschdiskle.5
      rmschle bitr4d $.
$}

${
  rmschreadle.1 $e |- ( ph -> Z e. CC ) $.
  rmschreadle.2 $e |- ( ph -> U e. CC ) $.
  rmschreadle.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  rmschreadle.4 $e |- ( ph -> L e. RR ) $.
  rmschreadle.5 $e |- ( ph -> 1 < L ) $.
  rmschreadle.6 $e |- ( ph -> ( abs ` Z ) < 1 ) $.
  $( Within the unit disk the Cayley reading is tested by a Euclidean disk
    centered at the unit direction divided by the level plus one. $)
  rmschreadle $p |- ( ph -> ( ( ( ( abs ` ( U - Z ) ) ^ 2 ) / ( 1 - ( ( abs `
    Z ) ^ 2 ) ) ) <_ L <-> ( abs ` ( ( U / ( L + 1 ) ) - Z ) ) <_ ( L / ( L +
    1 ) ) ) ) $=
    wph cU cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr cU cZ cmin co cabs cfv c2 cexp co cL c1 cZ cabs cfv
      c2 cexp co cmin co cmul co cle wbr cU cL c1 caddc co cdiv co cZ cmin co
      cabs cfv cL cL c1 caddc co cdiv co cle wbr wph cU cZ cmin co cabs cfv c2
      cexp co cL c1 cZ cabs cfv c2 cexp co cmin co wph cU cZ cmin co cabs cfv
      wph cU cZ cmin co wph cU cZ rmschreadle.2 rmschreadle.1 subcld abscld
      resqcld rmschreadle.4 wph cZ cabs cfv wph cZ rmschreadle.1 abscld wph cZ
      rmschreadle.1 absge0d rmschreadle.6 rmscden ledivmul2d wph cU cL cZ
      rmschreadle.1 rmschreadle.2 rmschreadle.3 rmschreadle.4 rmschreadle.5
      rmschdiskle bitr4d $.
$}

${
  rmschlt.1 $e |- ( ph -> Z e. CC ) $.
  rmschlt.2 $e |- ( ph -> U e. CC ) $.
  rmschlt.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  rmschlt.4 $e |- ( ph -> L e. RR ) $.
  rmschlt.5 $e |- ( ph -> 1 < L ) $.
  $( The cleared scan condition is equivalent to a squared-distance bound
    after dilation. $)
  rmschlt $p |- ( ph -> ( ( ( abs ` ( U - Z ) ) ^ 2 ) < ( L x. ( 1 - ( ( abs `
    Z ) ^ 2 ) ) ) <-> ( ( abs ` ( U - ( ( L + 1 ) x. Z ) ) ) ^ 2 ) < ( L ^ 2 )
    ) ) $=
    wph cU cZ cmin co cabs cfv c2 cexp co cL c1 cZ cabs cfv c2 cexp co cmin co
      cmul co clt wbr cU cL c1 caddc co cZ cmul co cmin co cabs cfv c2 cexp co
      cL caddc co cL c2 cexp co cL caddc co clt wbr cU cL c1 caddc co cZ cmul
      co cmin co cabs cfv c2 cexp co cL c2 cexp co clt wbr wph cU cZ cmin co
      cabs cfv c2 cexp co cL c1 cZ cabs cfv c2 cexp co cmin co cmul co clt wbr
      cL c1 caddc co cL cZ cabs cfv c2 cexp co cmul co cU cZ cmin co cabs cfv
      c2 cexp co caddc co cmul co cL c1 caddc co cL cmul co clt wbr cU cL c1
      caddc co cZ cmul co cmin co cabs cfv c2 cexp co cL caddc co cL c2 cexp
      co cL caddc co clt wbr wph cU cZ cmin co cabs cfv c2 cexp co cL c1 cZ
      cabs cfv c2 cexp co cmin co cmul co clt wbr cL cZ cabs cfv c2 cexp co
      cmul co cU cZ cmin co cabs cfv c2 cexp co caddc co cL clt wbr cL c1
      caddc co cL cZ cabs cfv c2 cexp co cmul co cU cZ cmin co cabs cfv c2
      cexp co caddc co cmul co cL c1 caddc co cL cmul co clt wbr wph cU cZ
      cmin co cabs cfv c2 cexp co cL c1 cZ cabs cfv c2 cexp co cmin co cmul co
      clt wbr cU cZ cmin co cabs cfv c2 cexp co cL cL cZ cabs cfv c2 cexp co
      cmul co cmin co clt wbr cL cZ cabs cfv c2 cexp co cmul co cU cZ cmin co
      cabs cfv c2 cexp co caddc co cL clt wbr wph cL c1 cZ cabs cfv c2 cexp co
      cmin co cmul co cL cL cZ cabs cfv c2 cexp co cmul co cmin co cU cZ cmin
      co cabs cfv c2 cexp co clt wph cL c1 cZ cabs cfv c2 cexp co cmin co cmul
      co cL c1 cmul co cL cZ cabs cfv c2 cexp co cmul co cmin co cL cL cZ cabs
      cfv c2 cexp co cmul co cmin co wph cL c1 cZ cabs cfv c2 cexp co wph cL
      rmschlt.4 recnd wph 1cnd wph cZ cabs cfv c2 cexp co wph cZ cabs cfv wph
      cZ rmschlt.1 abscld resqcld recnd subdid wph cL c1 cmul co cL cL cZ cabs
      cfv c2 cexp co cmul co cmin wph cL wph cL rmschlt.4 recnd mulridd oveq1d
      eqtrd breq2d wph cL cZ cabs cfv c2 cexp co cmul co cU cZ cmin co cabs
      cfv c2 cexp co cL wph cL cZ cabs cfv c2 cexp co rmschlt.4 wph cZ cabs
      cfv wph cZ rmschlt.1 abscld resqcld remulcld wph cU cZ cmin co cabs cfv
      wph cU cZ cmin co wph cU cZ rmschlt.2 rmschlt.1 subcld abscld resqcld
      rmschlt.4 ltaddsub2d bitr4d wph cL cZ cabs cfv c2 cexp co cmul co cU cZ
      cmin co cabs cfv c2 cexp co caddc co cL cL c1 caddc co wph cL cZ cabs
      cfv c2 cexp co cmul co cU cZ cmin co cabs cfv c2 cexp co wph cL cZ cabs
      cfv c2 cexp co rmschlt.4 wph cZ cabs cfv wph cZ rmschlt.1 abscld resqcld
      remulcld wph cU cZ cmin co cabs cfv wph cU cZ cmin co wph cU cZ
      rmschlt.2 rmschlt.1 subcld abscld resqcld readdcld rmschlt.4 wph cL
      rmschlt.4 rmschlt.5 rmscladd ltmul2d bitrd wph cL c1 caddc co cL cZ cabs
      cfv c2 cexp co cmul co cU cZ cmin co cabs cfv c2 cexp co caddc co cmul
      co cU cL c1 caddc co cZ cmul co cmin co cabs cfv c2 cexp co cL caddc co
      cL c1 caddc co cL cmul co cL c2 cexp co cL caddc co clt wph cU cL cZ
      rmschlt.1 rmschlt.2 rmschlt.3 rmschlt.4 rmschbal wph cL c1 caddc co cL
      cmul co cL cL cmul co cL caddc co cL c2 cexp co cL caddc co wph cL cL
      wph cL rmschlt.4 recnd wph cL rmschlt.4 recnd adddirp1d wph cL cL cmul
      co cL c2 cexp co cL caddc wph cL c2 cexp co cL cL cmul co wph cL wph cL
      rmschlt.4 recnd sqvald eqcomd oveq1d eqtrd breq12d bitrd wph cU cL c1
      caddc co cZ cmul co cmin co cabs cfv c2 cexp co cL c2 cexp co cL wph cU
      cL c1 caddc co cZ cmul co cmin co cabs cfv wph cU cL c1 caddc co cZ cmul
      co cmin co wph cU cL c1 caddc co cZ cmul co rmschlt.2 wph cL c1 caddc co
      cZ wph cL c1 caddc co wph cL rmschlt.4 rmschlt.5 rmscladd rpcnd
      rmschlt.1 mulcld subcld abscld resqcld wph cL rmschlt.4 resqcld
      rmschlt.4 ltadd1d bitr4d $.
$}

${
  rmschdisklt.1 $e |- ( ph -> Z e. CC ) $.
  rmschdisklt.2 $e |- ( ph -> U e. CC ) $.
  rmschdisklt.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  rmschdisklt.4 $e |- ( ph -> L e. RR ) $.
  rmschdisklt.5 $e |- ( ph -> 1 < L ) $.
  $( A Euclidean disk test for a single scan direction, valid even before
    assuming membership in the unit disk. $)
  rmschdisklt $p |- ( ph -> ( ( abs ` ( ( U / ( L + 1 ) ) - Z ) ) < ( L / ( L
    + 1 ) ) <-> ( ( abs ` ( U - Z ) ) ^ 2 ) < ( L x. ( 1 - ( ( abs ` Z ) ^ 2 )
    ) ) ) ) $=
    wph cU cL c1 caddc co cdiv co cZ cmin co cabs cfv cL cL c1 caddc co cdiv
      co clt wbr cU cL c1 caddc co cZ cmul co cmin co cabs cfv c2 cexp co cL
      c2 cexp co clt wbr cU cZ cmin co cabs cfv c2 cexp co cL c1 cZ cabs cfv
      c2 cexp co cmin co cmul co clt wbr wph cU cL c1 caddc co cdiv co cZ cmin
      co cabs cfv cL cL c1 caddc co cdiv co clt wbr cU cL c1 caddc co cZ cmul
      co cmin co cabs cfv cL clt wbr cU cL c1 caddc co cZ cmul co cmin co cabs
      cfv c2 cexp co cL c2 cexp co clt wbr wph cU cL c1 caddc co cdiv co cZ
      cmin co cabs cfv cL cL c1 caddc co cdiv co clt wbr cU cL c1 caddc co cZ
      cmul co cmin co cabs cfv cL c1 caddc co cdiv co cL cL c1 caddc co cdiv
      co clt wbr cU cL c1 caddc co cZ cmul co cmin co cabs cfv cL clt wbr wph
      cU cL c1 caddc co cdiv co cZ cmin co cabs cfv cU cL c1 caddc co cZ cmul
      co cmin co cabs cfv cL c1 caddc co cdiv co cL cL c1 caddc co cdiv co clt
      wph cL c1 caddc co cU cZ rmschdisklt.1 rmschdisklt.2 wph cL
      rmschdisklt.4 rmschdisklt.5 rmscladd rmschdist breq1d wph cU cL c1 caddc
      co cZ cmul co cmin co cabs cfv cL cL c1 caddc co wph cU cL c1 caddc co
      cZ cmul co cmin co wph cU cL c1 caddc co cZ cmul co rmschdisklt.2 wph cL
      c1 caddc co cZ wph cL c1 caddc co wph cL rmschdisklt.4 rmschdisklt.5
      rmscladd rpcnd rmschdisklt.1 mulcld subcld abscld rmschdisklt.4 wph cL
      rmschdisklt.4 rmschdisklt.5 rmscladd ltdiv1d bitr4d wph cU cL c1 caddc
      co cZ cmul co cmin co cabs cfv cL wph cU cL c1 caddc co cZ cmul co cmin
      co wph cU cL c1 caddc co cZ cmul co rmschdisklt.2 wph cL c1 caddc co cZ
      wph cL c1 caddc co wph cL rmschdisklt.4 rmschdisklt.5 rmscladd rpcnd
      rmschdisklt.1 mulcld subcld abscld rmschdisklt.4 wph cU cL c1 caddc co
      cZ cmul co cmin co wph cU cL c1 caddc co cZ cmul co rmschdisklt.2 wph cL
      c1 caddc co cZ wph cL c1 caddc co wph cL rmschdisklt.4 rmschdisklt.5
      rmscladd rpcnd rmschdisklt.1 mulcld subcld absge0d wph cL wph cL
      rmschdisklt.4 wph cc0 c1 cL wph 0red wph 1red rmschdisklt.4 cc0 c1 clt
      wbr wph 0lt1 a1i rmschdisklt.5 lttrd elrpd rpge0d lt2sqd bitrd wph cU cL
      cZ rmschdisklt.1 rmschdisklt.2 rmschdisklt.3 rmschdisklt.4 rmschdisklt.5
      rmschlt bitr4d $.
$}

${
  rmschreadlt.1 $e |- ( ph -> Z e. CC ) $.
  rmschreadlt.2 $e |- ( ph -> U e. CC ) $.
  rmschreadlt.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  rmschreadlt.4 $e |- ( ph -> L e. RR ) $.
  rmschreadlt.5 $e |- ( ph -> 1 < L ) $.
  rmschreadlt.6 $e |- ( ph -> ( abs ` Z ) < 1 ) $.
  $( Within the unit disk the Cayley reading is tested by a Euclidean disk
    centered at the unit direction divided by the level plus one. $)
  rmschreadlt $p |- ( ph -> ( ( ( ( abs ` ( U - Z ) ) ^ 2 ) / ( 1 - ( ( abs `
    Z ) ^ 2 ) ) ) < L <-> ( abs ` ( ( U / ( L + 1 ) ) - Z ) ) < ( L / ( L + 1
    ) ) ) ) $=
    wph cU cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL clt wbr cU cZ cmin co cabs cfv c2 cexp co cL c1 cZ cabs cfv
      c2 cexp co cmin co cmul co clt wbr cU cL c1 caddc co cdiv co cZ cmin co
      cabs cfv cL cL c1 caddc co cdiv co clt wbr wph cU cZ cmin co cabs cfv c2
      cexp co cL c1 cZ cabs cfv c2 cexp co cmin co wph cU cZ cmin co cabs cfv
      wph cU cZ cmin co wph cU cZ rmschreadlt.2 rmschreadlt.1 subcld abscld
      resqcld rmschreadlt.4 wph cZ cabs cfv wph cZ rmschreadlt.1 abscld wph cZ
      rmschreadlt.1 absge0d rmschreadlt.6 rmscden ltdivmul2d wph cU cL cZ
      rmschreadlt.1 rmschreadlt.2 rmschreadlt.3 rmschreadlt.4 rmschreadlt.5
      rmschdisklt bitr4d $.
$}

${
  rmschout.1 $e |- ( ph -> Z e. CC ) $.
  rmschout.2 $e |- ( ph -> U e. CC ) $.
  rmschout.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  rmschout.4 $e |- ( ph -> L e. RR ) $.
  rmschout.5 $e |- ( ph -> 1 < L ) $.
  rmschout.6 $e |- ( ph -> ( abs ` ( ( U / ( L + 1 ) ) - Z ) ) <_ ( L / ( L +
    1 ) ) ) $.
  rmschout.7 $e |- ( ph -> ( abs ` ( ( -u U / ( L + 1 ) ) - Z ) ) <_ ( L / ( L
    + 1 ) ) ) $.
  $( A pair of opposite closed horodisks already bounds the squared radius. No
    prior unit disk hypothesis is needed. $)
  rmschout $p |- ( ph -> ( ( abs ` Z ) ^ 2 ) <_ ( ( L - 1 ) / ( L + 1 ) ) ) $=
    wph cZ cabs cfv c2 cexp co cL c1 cmin co cL c1 caddc co cdiv co cle wbr c1
      cZ cabs cfv c2 cexp co caddc co cL c1 cZ cabs cfv c2 cexp co cmin co
      cmul co cle wbr wph cU cZ cmin co cabs cfv c2 cexp co cU cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co caddc co cL c1 cZ cabs cfv
      c2 cexp co cmin co cmul co wph cU cZ cmin co cabs cfv wph cU cZ cmin co
      wph cU cZ rmschout.2 rmschout.1 subcld abscld resqcld wph cU cneg cZ
      cmin co cabs cfv wph cU cneg cZ cmin co wph cU cneg cZ wph cU rmschout.2
      negcld rmschout.1 subcld abscld resqcld wph c1 cZ cabs cfv c2 cexp co
      wph 1red wph cZ cabs cfv wph cZ rmschout.1 abscld resqcld readdcld wph
      cL c1 cZ cabs cfv c2 cexp co cmin co rmschout.4 wph c1 cZ cabs cfv c2
      cexp co wph 1red wph cZ cabs cfv wph cZ rmschout.1 abscld resqcld
      resubcld remulcld wph cU cL c1 caddc co cdiv co cZ cmin co cabs cfv cL
      cL c1 caddc co cdiv co cle wbr cU cZ cmin co cabs cfv c2 cexp co cL c1
      cZ cabs cfv c2 cexp co cmin co cmul co cle wbr rmschout.6 wph cU cL cZ
      rmschout.1 rmschout.2 rmschout.3 rmschout.4 rmschout.5 rmschdiskle mpbid
      wph cU cneg cL c1 caddc co cdiv co cZ cmin co cabs cfv cL cL c1 caddc co
      cdiv co cle wbr cU cneg cZ cmin co cabs cfv c2 cexp co cL c1 cZ cabs cfv
      c2 cexp co cmin co cmul co cle wbr rmschout.7 wph cU cneg cL cZ
      rmschout.1 wph cU rmschout.2 negcld wph cU cneg cabs cfv cU cabs cfv c1
      wph cU rmschout.2 absnegd rmschout.3 eqtrd rmschout.4 rmschout.5
      rmschdiskle mpbid wph cU cZ cmin co cabs cfv c2 cexp co cU cneg cZ cmin
      co cabs cfv c2 cexp co caddc co cU cZ cmin co cabs cfv c2 cexp co cU cZ
      caddc co cabs cfv c2 cexp co caddc co c2 c1 cZ cabs cfv c2 cexp co caddc
      co cmul co wph cU cneg cZ cmin co cabs cfv c2 cexp co cU cZ caddc co
      cabs cfv c2 cexp co cU cZ cmin co cabs cfv c2 cexp co caddc wph cU cZ
      rmschout.1 rmschout.2 rmscopp oveq2d wph cU cZ rmschout.1 rmschout.2
      rmschout.3 rmscpara eqtrd rmscave wph cZ cabs cfv c2 cexp co cL wph cZ
      cabs cfv wph cZ rmschout.1 abscld resqcld rmschout.4 rmschout.5 rmscrad
      mpbird $.
$}

${
  rmschin.1 $e |- ( ph -> Z e. CC ) $.
  rmschin.2 $e |- ( ph -> U e. CC ) $.
  rmschin.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  rmschin.4 $e |- ( ph -> L e. RR ) $.
  rmschin.5 $e |- ( ph -> 1 < L ) $.
  rmschin.6 $e |- ( ph -> ( abs ` ( ( U / ( L + 1 ) ) - Z ) ) <_ ( L / ( L + 1
    ) ) ) $.
  rmschin.7 $e |- ( ph -> ( abs ` ( ( -u U / ( L + 1 ) ) - Z ) ) <_ ( L / ( L
    + 1 ) ) ) $.
  $( Opposite closed horodisks meet only inside the open unit disk. $)
  rmschin $p |- ( ph -> ( abs ` Z ) < 1 ) $=
    wph cZ cabs cfv c1 clt wbr cZ cabs cfv c2 cexp co c1 c2 cexp co clt wbr
      wph cZ cabs cfv c2 cexp co c1 c1 c2 cexp co clt wph cZ cabs cfv c2 cexp
      co cL c1 cmin co cL c1 caddc co cdiv co c1 wph cZ cabs cfv wph cZ
      rmschin.1 abscld resqcld wph cL c1 cmin co cL c1 caddc co cdiv co wph cL
      rmschin.4 rmschin.5 rmscrhop rpred wph 1red wph cU cL cZ rmschin.1
      rmschin.2 rmschin.3 rmschin.4 rmschin.5 rmschin.6 rmschin.7 rmschout wph
      cL rmschin.4 rmschin.5 rmscrhol lelttrd c1 c2 cexp co c1 wceq wph sq1
      a1i breqtrrd wph cZ cabs cfv c1 wph cZ rmschin.1 abscld wph 1red wph cZ
      rmschin.1 absge0d cc0 c1 cle wbr wph 0le1 a1i lt2sqd mpbird $.
$}
