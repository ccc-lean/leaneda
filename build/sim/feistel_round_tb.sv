module feistel_round_tb;
  logic clk = 0;
  logic rst;
  logic rst_t;
  logic [8-1:0] l;
  logic [8-1:0] r;
  logic [8-1:0] k;
  logic [8-1:0] nl;
  logic [8-1:0] nr;
  logic [8-1:0] t_l;
  logic [8-1:0] t_r;
  logic [8-1:0] t_k;
  logic [8-1:0] t_e_nl;
  logic [8-1:0] t_e_nr;
  leaneda_examples_feistel_round dut (.clk(clk), .rst(rst), .l(l), .r(r), .k(k), .nl(nl), .nr(nr));
  always #5 clk = ~clk;
  integer tb_fd;
  integer tb_code;
  integer tb_k;
  integer tb_errs;
  logic tb_ok;
  initial begin
    tb_fd = $fopen("feistel_round.vectors", "r");
    if (tb_fd == 0) begin $display("VECTORS FAIL: cannot open vectors"); $finish; end
    tb_k = 0; tb_errs = 0; rst = 1; 
    while (!$feof(tb_fd)) begin
      @(negedge clk);
      tb_code = $fscanf(tb_fd, "%h %h %h %h %h %h", rst_t, t_l, t_r, t_k, t_e_nl, t_e_nr);
      if (tb_code == 6) begin
    rst = rst_t;
    l = t_l;
    r = t_r;
    k = t_k;
      #1;
      tb_ok = (tb_k >= 1);
          if (tb_ok && nl !== t_e_nl) begin $display("MISMATCH nl k=%0d got=%h exp=%h", tb_k, nl, t_e_nl); tb_errs = tb_errs + 1; end
          if (tb_ok && nr !== t_e_nr) begin $display("MISMATCH nr k=%0d got=%h exp=%h", tb_k, nr, t_e_nr); tb_errs = tb_errs + 1; end
      tb_k = tb_k + 1;
      end
    end
    if (tb_errs == 0) $display("VECTORS PASS %0d cycles", tb_k);
    else $display("VECTORS FAIL %0d mismatches", tb_errs);
    $finish;
  end
endmodule
