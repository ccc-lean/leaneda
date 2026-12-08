module counter8_top_tb;
  logic clk = 0;
  logic rst;
  logic rst_t;
  logic [1-1:0] en;
  logic [8-1:0] cnt_out;
  logic [1-1:0] t_en;
  logic [8-1:0] t_e_cnt_out;
  leaneda_examples_counter8_top dut (.clk(clk), .rst(rst), .en(en), .cnt_out(cnt_out));
  always #5 clk = ~clk;
  integer tb_fd;
  integer tb_code;
  integer tb_k;
  integer tb_errs;
  logic tb_ok;
  initial begin
    tb_fd = $fopen("counter8_top.vectors", "r");
    if (tb_fd == 0) begin $display("VECTORS FAIL: cannot open vectors"); $finish; end
    tb_k = 0; tb_errs = 0; rst = 1; 
    while (!$feof(tb_fd)) begin
      @(negedge clk);
      tb_code = $fscanf(tb_fd, "%h %h %h", rst_t, t_en, t_e_cnt_out);
      if (tb_code == 3) begin
    rst = rst_t;
    en = t_en;
      #1;
      tb_ok = (tb_k >= 1);
          if (tb_ok && cnt_out !== t_e_cnt_out) begin $display("MISMATCH cnt_out k=%0d got=%h exp=%h", tb_k, cnt_out, t_e_cnt_out); tb_errs = tb_errs + 1; end
      tb_k = tb_k + 1;
      end
    end
    if (tb_errs == 0) $display("VECTORS PASS %0d cycles", tb_k);
    else $display("VECTORS FAIL %0d mismatches", tb_errs);
    $finish;
  end
endmodule
