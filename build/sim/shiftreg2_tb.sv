module shiftreg2_tb;
  logic clk = 0;
  logic rst;
  logic rst_t;
  logic [8-1:0] d;
  logic [8-1:0] out;
  logic [8-1:0] t_d;
  logic [8-1:0] t_e_out;
  leaneda_examples_shiftreg2 dut (.clk(clk), .rst(rst), .d(d), .out(out));
  always #5 clk = ~clk;
  integer tb_fd;
  integer tb_code;
  integer tb_k;
  integer tb_errs;
  logic tb_ok;
  initial begin
    tb_fd = $fopen("shiftreg2.vectors", "r");
    if (tb_fd == 0) begin $display("VECTORS FAIL: cannot open vectors"); $finish; end
    tb_k = 0; tb_errs = 0; rst = 1; 
    while (!$feof(tb_fd)) begin
      @(negedge clk);
      tb_code = $fscanf(tb_fd, "%h %h %h", rst_t, t_d, t_e_out);
      if (tb_code == 3) begin
    rst = rst_t;
    d = t_d;
      #1;
      tb_ok = (tb_k >= 1);
          if (tb_ok && out !== t_e_out) begin $display("MISMATCH out k=%0d got=%h exp=%h", tb_k, out, t_e_out); tb_errs = tb_errs + 1; end
      tb_k = tb_k + 1;
      end
    end
    if (tb_errs == 0) $display("VECTORS PASS %0d cycles", tb_k);
    else $display("VECTORS FAIL %0d mismatches", tb_errs);
    $finish;
  end
endmodule
